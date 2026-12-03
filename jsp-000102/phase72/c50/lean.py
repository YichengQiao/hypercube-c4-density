"""Physical LRAT checks, independent of both half-quota reductions."""
import sys
from scan import *
import shutil
P=J/'phase71/column'
sys.path.insert(0,str(P))
from label import labels,formula,lines
B=J/'phase68/h11sat'
def charts():
    out={}
    source=read(D/'rows-253.json.gz')['checked']['groups']
    rows=[x for r in source.values()for x in r['rows']]
    assert len(rows)==25
    for j,(w,*q) in enumerate(rows):
        h=int(w,16);pts=[k for k in range(64)if h>>k&1]
        z=tuple(sorted(q))
        best=None
        for p in itertools.permutations(range(6)):
            if tuple(q[k]for k in p)!=z:continue
            sites=[sum((x>>k&1)<<i for i,k in enumerate(p))for x in pts]
            for tr in range(64):
                m=sum(1<<(x^tr)for x in sites)
                if best is None or m<best:best=m;iso=[j,list(p),tr]
        out.setdefault((z,best),[]).append(iso)
    return [dict(h=h,goal=list(q),maps=maps)for (q,h),maps in sorted(out.items())]
def run(o):
    start=cpu();wall=time.monotonic()
    evidence=D/'cores.json.gz'
    ds=charts()
    files={f.name:f.read_bytes()for f in (B/'Check68.lean',J/'phase63/localproof/LocalCaps63.lean',
           B/'Bridge68.lean',P/'ColumnGroup71.lean',D/'Winner72.lean',D/'q7.edges')}
    terms=[];lock=[];traces=[] if o.find else read(evidence)['traces']
    with tempfile.TemporaryDirectory()as td:
        wd=Path(td)
        if o.find:
            from pysat.solvers import Solver
            sys.path.insert(0,str(J/'phase61/shore'))
            from compact import compact
            subprocess.run(['gcc','-O2',J.parent/'proof/q6_recheck/drat-trim.c','-o',wd/'cc'],check=True,capture_output=True)
        for i,e in enumerate(ds):
            h=e['h'];q=[e['goal']]
            n,cs,_=formula(h,q,target=253)
            doc=(f'p cnf {n} {len(cs)}\n'+''.join(' '.join(map(str,r))+' 0\n'for r in cs)).encode()
            lock.append(dict(cnf_sha=sha(doc),**e))
            if o.find:
                with Solver(name='cadical195',bootstrap_with=cs,with_proof=True)as sol:
                    sol.conf_budget(30000);assert sol.solve_limited() is False
                    raw=('\n'.join(sol.get_proof())+'\n').encode()
                (wd/'f').write_bytes(doc);(wd/'p').write_bytes(raw)
                r=subprocess.run([wd/'cc','f','p','-L','lrat'],cwd=wd,capture_output=True,check=True)
                assert b's VERIFIED' in r.stdout
                c=compact(doc,(wd/'lrat').read_bytes())
                traces.append([sha(raw),c['core.ids'].decode(),c['dense.lrat'].decode()])
            _,ids,proof=traces[i]
            ids0=[int(s)for s in ids.split()]
            assert sorted(set(ids0))==ids0 and 1<=ids0[0] and ids0[-1]<=len(cs)
            data=labels(h,q,n,cs,ids)
            data.update({'core.txt':lines(cs[k-1]for k in ids0),'trace.lrat':proof.encode()})
            term=f'readSheet {i} {h}'
            for k in ['goals.txt','core.txt','trace.lrat','tags.txt','lines.txt']:
                name=f'c50-{i}-{k}';files[name]=data[k]
                term+=f' (include_str "{name}")'
            terms.append(term)
    text='import ColumnGroup71\nnamespace C50\nopen ColumnGroup71 Holes68.Physical\ndef cases : List Sheet := [\n'+',\n'.join(terms)+']\n'
    text+='''theorem checked : cases.all certifiedSheet = true := by native_decide
theorem count : cases.length = 3 := rfl
theorem noPhysicalSheet (p : Sheet) (hp : p ∈ cases) (g : List Nat)
    (hg : g ∈ p.goals) (a b : Nat → Bool) (h : squareFree p.board.holes a b) : ¬goalsMet g a b :=
  excludes p (List.all_eq_true.mp checked p hp) g hg a b h
#print axioms noPhysicalSheet
end C50
'''
    files['C50.lean']=text.encode()
    hashes={k:sha(v)for k,v in files.items()}
    packet=dict(charts=lock,traces=traces,hashes=hashes)
    if o.find and not evidence.exists():evidence.write_bytes(gzip.compress(json.dumps(packet).encode(),mtime=0))
    else:assert read(evidence)==packet
    print('Prepared',len(ds),'sheets with multiplicities',[len(d['maps']) for d in ds],round(cpu()-start,3),flush=True)
    def export(wd):
        for name,data in files.items():(wd/name).write_bytes(data)
        mods=[f[:-5]for f in files if f.endswith('.lean')]
        (wd/'modules.txt').write_text('\n'.join(mods)+'\n');return mods
    if o.export:
        o.export.mkdir(parents=True,exist_ok=False)
        export(o.export)
    if not o.lean:return
    lean=o.lean.resolve();win=lean.suffix=='.exe'
    assert 'version 4.19.0' in subprocess.check_output([lean,'--version'],text=True)
    def path(kind,p):return subprocess.check_output(['wslpath',kind,str(p)],text=True).strip()
    root=path('-u',subprocess.check_output(['python.exe','-c','import tempfile;print(tempfile.gettempdir())'],text=True).strip())if win else None
    with tempfile.TemporaryDirectory(dir=root)as tmp:
        wd=Path(tmp);mods=export(wd)
        args=(['python.exe',path('-w',B/'compile.py'),path('-w',lean),path('-w',wd)]if win else [sys.executable,'-B',B/'compile.py',lean,wd])
        usage=json.loads(subprocess.check_output(args+mods,text=True))
    rec=dict(evidence_sha=sha(evidence.read_bytes()),usage=usage,including_discovery=o.find,
             cpu_s=round(cpu()-start+(sum(r['cpu_s']for r in usage.values())if win else 0),3),
             wall_s=round(time.monotonic()-wall,3),peak_lean_kib=max(r['peak_KiB']for r in usage.values()))
    if o.record:(D/'lean.json').write_text(json.dumps(rec,indent=2)+'\n')
    else:assert json.loads((D/'lean.json').read_text())['evidence_sha']==rec['evidence_sha']
    print(rec['cpu_s'],rec['wall_s'],rec['peak_lean_kib'],usage['C50']['output'],usage['Winner72']['output'])
if __name__=='__main__':
    a=argparse.ArgumentParser()
    a.add_argument('--lean',type=Path);a.add_argument('--export',type=Path)
    a.add_argument('--find',action='store_true');a.add_argument('--record',action='store_true')
    run(a.parse_args())
