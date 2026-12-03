from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]))
from maxima import *
sys.path.append(str(J/'phase61/shore'))
from compact import compact
P=D;D=P/'lean';S=J/'phase71/column'
def sha(d):return hashlib.sha256(d).hexdigest()
def lines(rows):
    return ''.join(' '.join(map(str,v))+'\n'for v in rows).encode()
def labels(h,ds,n,cs,core_ids):
    tags=[];rules=[];active=[]
    for x in range(64):
        for i in range(6):
            if x>>i&1:continue
            k=32*i + x%2**i + x//2**(i+1)*2**i
            tags.extend([[0,k],[1,k]])
            if not ((h>>x)|(h>>(x+2**i)))&1:active.append(k)
    for k in active:tags.append([2,k]);rules.extend([[0,k],[1,k]])
    for pair in range(15):
        for sheet in range(2):
            rules.extend([2+sheet,pair*16+y]for y in range(16))
    for d in range(6):
        cap=64-sum(k//32==d for k in active)
        limits=[cap-v[d] for v in ds];width=1+max(limits)
        def build(l,r):
            if r-l==1:return 1
            mid=(l+r)//2;x=build(l,mid);y=build(mid,r)
            out=min(r-l,width)
            tags.extend([4,d,l,r,k] for k in range(1,out+1))
            rules.extend([4,d,l,mid,r,i,j]for i in range(x+1)for j in range(y+1)if 1<=i+j<=out)
            return out
        build(0,cap)
        rules.append([5,d,width])
    assert len(tags)==n and len(rules)==len(cs)
    return {'goals.txt':lines(ds),'tags.txt':lines(tags),'lines.txt':lines(rules[int(ix)-1]for ix in core_ids.split())}
def records():
    order=[]
    for x in range(64):
        for i in range(6):
            if (x>>i)&1:continue
            e=32*i+x%2**i+(x//2**(i+1)<<i)
            order.extend([e,192+e])
    assert sorted(order)==list(range(384))
    with tempfile.TemporaryDirectory()as td:
        d=Path(td)
        subprocess.run(['gcc','-O2',J.parent/'proof/q6_recheck/drat-trim.c','-o',d/'cc'],check=True,capture_output=True)
        for ix,h,goal in inputs():
            old=read(P/f'chart-{ix}.json.gz')['checked']
            assert h==int(old['h'],16) and goal==old['q'] and sum(goal)==247
            n,base=encode(h,goal)
            words=[int(v,16)for v in old['words']]
            cs=base+[[k+1 for k in range(384) if not (w>>k)&1]for w in words]
            doc=wire(n,cs);assert sha(doc)==old['sha']
            (d/'d').write_bytes(doc);(d/'p').write_text(old['proof'])
            p=subprocess.run([d/'cc','d','p','-L','trace'],cwd=d,check=True,capture_output=True)
            assert b's VERIFIED'in p.stdout
            core=compact(doc,(d/'trace').read_bytes())
            rows=list(map(int,core['core.ids'].split()))
            m=len(base);assert rows==sorted(set(rows)) and min(rows)>=1
            assert [k-m for k in rows if k>m]==list(range(1,len(words)+1))
            files=labels(h,[goal],n,base,' '.join(str(k)for k in rows if k<=m))
            vals=[sum(1<<t for k,t in enumerate(order)if w>>k&1)for w in words]
            files['words.txt']=lines([[v]for v in vals])
            files['trace.lrat']=core['dense.lrat']
            files['core.txt']=lines(cs[k-1]for k in rows)
            print(ix,len(words),len(files['trace.lrat']),flush=True)
            yield ix,h,files

import shutil
BRIDGE=J/'phase68/h11sat'
def path(kind,p):return subprocess.check_output(['wslpath',kind,str(p)],text=True).strip()
def build(a):
    start=cpu();wall=time.monotonic();lean=a.lean.resolve()if a.lean else None;win=lean and lean.suffix=='.exe'
    root=path('-u',subprocess.check_output(['python.exe','-c','import tempfile;print(tempfile.gettempdir())'],text=True).strip())if win else None
    mods=[];usage={};hashes={};trace_size=0;ids=[];args=None
    name='P247'
    with tempfile.TemporaryDirectory(dir=root)as wd:
        wd=Path(wd)
        def compile(mod,src):
            (wd/(mod+'.lean')).write_bytes(src)
            mods.append(mod);hashes[mod]=sha(src)
            if args:usage.update(json.loads(subprocess.check_output(args+[mod],text=True)))
        if lean:
            version=subprocess.check_output([lean,'--version'],text=True).strip()
            assert 'version 4.19.0' in version and '6caaee842e94'in version
            args=(['python.exe',path('-w',BRIDGE/'compile.py'),path('-w',lean),path('-w',wd)]if win else [sys.executable,'-B',BRIDGE/'compile.py',lean,wd])
        for f in [BRIDGE/'Check68.lean',J/'phase63/localproof/LocalCaps63.lean',BRIDGE/'Bridge68.lean',S/'ColumnGroup71.lean', D/'Down72.lean']:
            compile(f.stem,f.read_bytes())
        batches=[];terms=[];inputs_sha=hashlib.sha256();size=0
        def flush():
            if not terms:return
            mod=name+'Batch'+str(len(batches))
            text='import Down72\nnamespace '+mod+'\nopen ColumnGroup71 Down72\ndef cases : List Item := [\n'+',\n'.join(terms)+']\n'
            text+='theorem checked : cases.all Down72.accepts = true := by native_decide\n'
            text+='theorem bounds : cases.all Down72.bounded = true := by native_decide\n'
            text+='theorem count : cases.length = '+str(len(terms))+' := rfl\nend '+mod+'\n'
            compile(mod,text.encode());batches.append(mod);terms.clear()
        from contextlib import closing
        with closing(records())as inp:
            for ix,h,files in inp:
                trace=files['trace.lrat']
                if terms and size+len(trace)>11500000:flush();size=0
                ids.append(ix);trace_size+=len(trace);size+=len(trace)
                term=f'item (readSheet {ix} {h}'
                for k in ['goals.txt','core.txt','trace.lrat','tags.txt','lines.txt','words.txt']:
                    if k=='words.txt':term+=')'
                    ref=f'down-{ix}-{k}';(wd/ref).write_bytes(files[k])
                    inputs_sha.update(f'{ref} {sha(files[k])}\n'.encode())
                    term+=f' (include_str "{ref}")'
                terms.append(term)
                if len(terms)>=32:flush();size=0
            flush()
        assert len(ids)==20 and ids==[k for k,_,_ in inputs()]
        src=''.join('import '+m+'\n'for m in batches)+'namespace '+name+'\nopen ColumnGroup71 Down72 Holes68.Physical\n'
        src+='set_option maxRecDepth 10000\nset_option maxHeartbeats 1000000\n'
        src+='def cases := '+' ++ '.join(m+'.cases'for m in batches)+'\n'
        src+='theorem count : cases.length = '+str(len(ids))+' := by simp [cases,'+','.join(m+'.count'for m in batches)+']\n'
        src+='theorem valid : cases.all Down72.accepts = true := by simp [cases,'+','.join(m+'.checked'for m in batches)+']\n'
        src+='theorem bounds : cases.all Down72.bounded = true := by simp [cases,'+','.join(m+'.bounds'for m in batches)+']\n'
        src+='''theorem covered (p : Item) (hp : p ∈ cases) (g : List Nat)
    (mem : g∈p.sheet.goals) (a b : Nat → Bool)
    (h : squareFree p.sheet.board.holes a b) (hg : goalsMet g a b) :
    ∃w∈p.words, contained w a b :=
  Down72.covers p (List.all_eq_true.mp valid p hp) g mem a b h hg
theorem split (p : Item) (hp : p ∈ cases) (g : List Nat)
    (mem : g∈p.sheet.goals) (a b : Nat → Bool)
    (h : squareFree p.sheet.board.holes a b) (hg : goalsMet g a b)
    (total : size a+size b=247) :
    (size a=123 ∧ size b=124) ∨ (size a=124 ∧ size b=123) :=
  Down72.split p (List.all_eq_true.mp valid p hp) (List.all_eq_true.mp bounds p hp)
    g mem a b h hg total
#print axioms covered
#print axioms split
end '''+name+'\n'
        compile(name,src.encode())
        if a.export:
            a.export.mkdir(exist_ok=False,parents=True)
            (a.export/'modules.txt').write_text('\n'.join(mods)+'\n')
            for f in wd.iterdir():
                if f.suffix in ('.lean','.txt','.lrat','.edges'):shutil.copyfile(f,a.export/f.name)
    check=dict(ids=ids,sources=hashes,inputs_sha=inputs_sha.hexdigest())
    file=D/(name+'.json')
    if not a.record:assert json.loads(file.read_text())['checked']==check
    if lean:
        info=dict(checked=check,usage=usage,traces=trace_size,cpu_s=round(cpu()-start+(sum(r['cpu_s']for r in usage.values())if win else 0),3),
                  wall_s=round(time.monotonic()-wall,3),peak_lean_kib=max(x['peak_KiB']for x in usage.values()))
        if a.record:file.write_text(json.dumps(info,indent=2)+'\n')
        print(len(ids),info['cpu_s'],info['wall_s'],info['peak_lean_kib'],usage[name]['output'])
if __name__=='__main__':
    ap=argparse.ArgumentParser()
    ap.add_argument('--lean',type=Path);ap.add_argument('--record',action='store_true')
    ap.add_argument('--export',type=Path)
    opt=ap.parse_args()
    build(opt)
