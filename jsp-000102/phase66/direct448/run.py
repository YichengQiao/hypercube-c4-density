"""Direct ordinary-integer verification, with an optional overall wall-clock deadline."""
import argparse,ast,hashlib,json,os,re,shutil,subprocess,tempfile,time
from collections import defaultdict
from pathlib import Path
D=Path(__file__).resolve().parent; audit=D.parent/'audit448';global_dir=D.parent/'global'
labels=['01','10','13','22','31']
def locked():
    path=D/'sources.json'
    required=['Direct448.lean','run.py','../audit448/StarPrice66.lean','../audit448/FiveTotals66.lean',
              *('../global/price-'+t+'.json' for t in labels),*('Raw'+t+'.lean' for t in labels)]
    doc=json.loads(path.read_text());assert set(doc)==set(required)
    for name,expected in doc.items():
        assert hashlib.sha256((D/name).read_bytes()).hexdigest()==expected,name
    for lbl in labels:assert (D/f'Raw{lbl}.lean').read_bytes()==source(lbl).encode('utf-8')
    return doc
def source(label):
    data=json.loads((global_dir/f'price-{label}.json').read_text())
    totals=(audit/'FiveTotals66.lean').read_text(encoding='utf-8')
    maxima=ast.literal_eval(re.search(r'def b'+str(labels.index(label))+r' : List Int := (\[[^\n]*\])',totals).group(1))
    kinds=['axis','omit','clique','stars','full'];group=defaultdict(list)
    for t,m,b,w in data['prices']:group[kinds.index(t),m].append((b,w))
    lines=['import Direct448','namespace Direct448.T'+label,'open StarPrice66','set_option maxRecDepth 100000'];names=[]
    for k,((tag,m),rows) in enumerate(sorted(group.items())):
        n=f'g{k}';names.append(n)
        lines.append(f'private def {n} : Group := ({tag},{m},'+str(rows)+')')
    lines+=['def groups : List Group := ['+','.join(names)+']','def maxima : List Int := '+str(maxima),
        'def demands : Array Nat := #'+str(data['demands']),
        'def losses : List (Nat × Nat) := '+str([(255-(1<<i)-(1<<j),(a<<i)|(b<<j)) for i,j,a,b in data['loss']])]
    num=lambda a:str(a) if a>=0 else '('+str(a)+')'
    U=sum(maxima);R=U+data['gap']
    lines+=['theorem all_sites : checked groups maxima = true := by native_decide',
            f'theorem totals : numeric groups demands losses maxima {num(R)} {num(U)} = true := by native_decide',
            'theorem every_upper (v : Nat) (b : Int) (p : (v,b) ∈ vs.zip maxima) (w : Nat) (h : w ∈ words) (a : allowed v w = true) : direct groups v w ≤ b := Direct448.upper groups maxima all_sites v b p w h a',
            'theorem every_max (v : Nat) (b : Int) (p : (v,b) ∈ vs.zip maxima) : ∃ w ∈ words, allowed v w = true ∧ direct groups v w = b := Direct448.optimum groups maxima all_sites v b p',
            '#print axioms all_sites','#print axioms totals','#print axioms every_upper','#print axioms every_max','end Direct448.T'+label]
    return '\n'.join(lines)+'\n'
def process_cost(p):
    if os.name!='nt':return {}
    from ctypes import byref,Structure,sizeof,windll,c_size_t,wintypes
    class FT(Structure):_fields_=[('lo',wintypes.DWORD),('hi',wintypes.DWORD)]
    class MC(Structure):_fields_=[('cb',wintypes.DWORD),('faults',wintypes.DWORD)]+[(s,c_size_t) for s in ('peak','ws','qpp','qp','qnp','qn','page','pagep')]
    h=wintypes.HANDLE(int(p._handle));t=[FT() for _ in range(4)];m=MC();m.cb=sizeof(m)
    assert windll.kernel32.GetProcessTimes(h,*map(byref,t)) and windll.psapi.GetProcessMemoryInfo(h,byref(m),m.cb)
    return dict(cpu=round(sum((x.hi<<32)|x.lo for x in t[2:])/1e7,4),peak_kib=m.peak//1024)
def run(exe,single,record,budget,chart):
    start=time.monotonic();deadline=None if budget is None else start+budget;done=[]
    locked()
    ordered=[chart] if chart else (['31'] if single else ['31','01','10','13'])
    with tempfile.TemporaryDirectory() as t:
        folder=Path(t)
        for tag in ['StarPrice66','Direct448',*ordered]:
            if deadline is not None and time.monotonic()>=deadline:break
            base=tag if len(tag)>2 else 'Raw'+tag
            if tag=='StarPrice66':data=(audit/'StarPrice66.lean').read_bytes()
            elif tag=='Direct448':data=(D/'Direct448.lean').read_bytes()
            else:data=(D/f'Raw{tag}.lean').read_bytes()
            path=folder/(base+'.lean');path.write_bytes(data)
            args=['-j','1']+(['-o',base+'.olean'] if len(tag)>2 else [])+[path.name]
            begin=time.monotonic()
            p=subprocess.Popen([exe,*args],cwd=folder,env={**os.environ,'LEAN_PATH':t},stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
            timed=False
            try:stdout=p.communicate(timeout=None if deadline is None else max(0.01,deadline-time.monotonic()))[0]
            except subprocess.TimeoutExpired:
                p.kill();stdout=p.communicate()[0];timed=True
            txt=stdout.decode('utf-8').strip();elapsed=time.monotonic()-begin
            passed=(not timed and p.returncode==0 and 'sorryAx' not in txt)
            done.append(dict(name=base,status='verified' if passed else ('timeout' if timed else 'error'),
               sha256=hashlib.sha256(data).hexdigest(),wall=round(elapsed,3),output=txt.splitlines(),**process_cost(p)))
            print(base,done[-1]['status'],round(elapsed,3),done[-1].get('cpu'),flush=True)
            if not passed:
                if not timed:print(txt,flush=True)
                break
    result=dict(budget_seconds=budget,total_wall=round(time.monotonic()-start,3),modules=done)
    if record:(D/(f'lean-{chart}.json' if chart else 'lean.json')).write_text(json.dumps(result,indent=2)+'\n')
    else:
        origin=D/(f'lean-{chart}.json' if chart and (D/f'lean-{chart}.json').exists() else 'lean.json')
        original=json.loads(origin.read_text())
        target={m['name']:m for m in original['modules']}
        for m in done:
            assert m['status']=='verified' and m['sha256']==target[m['name']]['sha256'] and m['output']==target[m['name']]['output']
        assert len(done)==2+len(ordered)
    assert all(x['status']=='verified' for x in done)
if __name__=='__main__':
    ap=argparse.ArgumentParser();ap.add_argument('--lean',default='lean');ap.add_argument('--single',action='store_true');ap.add_argument('--record',action='store_true');ap.add_argument('--budget',type=float,help='optional whole-run wall limit in seconds');ap.add_argument('--emit',choices=labels);ap.add_argument('--chart',choices=labels);ap.add_argument('--locks',action='store_true')
    opt=ap.parse_args()
    if opt.locks:
        locked();print('Fourteen input digests and five physical Lean transcriptions verified.')
    elif opt.emit:print(source(opt.emit),end='')
    else:run(shutil.which(opt.lean) or str(Path(opt.lean).resolve()),opt.single,opt.record,opt.budget,opt.chart)
