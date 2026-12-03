from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]))
from trits import *
from label import lines,labels
import shutil,hashlib
P=D;D=P/'lean';S=J/'phase71/column';BRIDGE=J/'phase68/h11sat'
def sha(x):return hashlib.sha256(x).hexdigest()
sources=('full','tail','tri','tri4','two','remain','hard')
def catalogue():
    g=groups()
    z=[]
    for bank in sources:
        raw=read(bank+'.json.gz')
        if bank in ('full','tail'):
            for row in raw['records']:
                if row[1]!='-':continue
                i=row[0];z.append((bank,i,g[i],None,row[2],row[-2],row[-1],raw['conf']))
        else:
            for row in raw:
                if not row['complete']:continue
                i=row['id']
                card=(g[i[0]][0],[g[i[0]][1][i[1]]])if isinstance(i,list)else g[i]
                z.append((bank,i,card,row['words'],row['sha'],row['trace'],row['bytes'],500000))
    assert len(z)==3594
    return z
def records(deck,sel):
    order=[32*i+x%2**i+(x//2**(i+1)<<i)for x in range(64)for i in range(6)if not(x>>i&1)]
    assert sorted(order)==list(range(192))
    with tempfile.TemporaryDirectory()as td:
        d=Path(td);checker(d)
        subprocess.run(['g++','-O2','-std=c++17',D/'lr.cpp','-o',d/'lr'],check=True,capture_output=True)
        for ix in sel:
            name,key,(h,goals),raw,lock,seals,size,budget=deck[ix]
            if ix%100==0 or size>1e7:print('generate',ix,name,key,'DRAT bytes',size,flush=True)
            n,base,_=formula(h,goals,246)
            if raw is None:num=n;cs=list(base);words=[];high={}
            else:
                num,cs,high=setup(h,goals)
                words=[int(v,16)for v in raw]
                cs+= [deny_trit(high,trit(w))for w in words]
            doc=wire(num,cs);assert sha(doc)==lock
            with Solver(name='cadical195',bootstrap_with=cs,with_proof=True)as s:
                s.conf_budget(budget)
                assert s.solve_limited()is False
                proof=('\n'.join(s.get_proof())+'\n').encode()
                assert sha(proof)==seals and len(proof)==size
            (d/'f').write_bytes(doc);(d/'proof').write_bytes(proof)
            out=subprocess.run([d/'c','f','proof','-L','trace'],cwd=d,check=True,capture_output=True)
            assert b's VERIFIED'in out.stdout
            with (d/'trace').open('rb') as fd:
                r=subprocess.run([d/'lr',str(len(cs))],stdin=fd,check=True,capture_output=True)
            rows=list(map(int,r.stderr.split()))
            m=len(base);assert rows==sorted(set(rows)) and min(rows)>=1 and max(rows)<=len(cs)
            files=labels(h,goals,n,base,' '.join(str(k)for k in rows if k<=m))
            extra=[order[e]for e in high]
            assert list(high.values())==list(range(n+1,n+len(high)+1))
            gs=[2*e+j for e in extra for j in [0,1]]
            stop=m+len(gs)
            assert stop+len(words)==len(cs)
            ws=[words[k-stop-1] for k in rows if k>stop]
            vals=[sum(1<<(t+192*j) for k,t in enumerate(order)for j in (0,1) if w>>(2*k+j)&1) for w in ws]
            files['words.txt']=lines([[v]for v in vals])
            files['guards.txt']=lines([[gs[k-m-1]]for k in rows if m<k<=stop])
            files['extra.txt']=lines([[v]for v in extra])
            files['trace.lrat']=r.stdout
            files['core.txt']=lines(cs[k-1]for k in rows)
            if ix%100==0 or size>1e7:print(ix,len(ws),len(files['trace.lrat']),flush=True)
            yield ix,h,files
def path(kind,p):return subprocess.check_output(['wslpath',kind,str(p)],text=True).strip()
def build(a):
    start=cpu();wall=time.monotonic();lean=a.lean.resolve()if a.lean else None;win=lean and lean.suffix=='.exe'
    root=path('-u',subprocess.check_output(['python.exe','-c','import tempfile;print(tempfile.gettempdir())'],text=True).strip())if win else None
    mods=[];usage={};hashes={};trace_size=0;ids=[];args=None
    deck=catalogue()
    if a.batch:
        lo,hi=a.batch; assert 0<=lo<hi<=len(deck)
        sel=list(range(lo,hi));name=f'P246_{lo}_{hi}'
    else:
        sel=[min((v[-2],k) for k,v in enumerate(deck)if v[0]==bank)[1]for bank in sources];name='P246Pilot'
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
        for f in [BRIDGE/'Check68.lean',J/'phase63/localproof/LocalCaps63.lean',BRIDGE/'Bridge68.lean',S/'ColumnGroup71.lean', D/'Trit72.lean']:
            compile(f.stem,f.read_bytes())
        batches=[];terms=[];inputs_sha=hashlib.sha256();size=0
        def flush():
            if not terms:return
            mod=name+'Batch'+str(len(batches))
            text='import Trit72\nnamespace '+mod+'\nopen ColumnGroup71 Trit72\ndef cases : List Item := [\n'+',\n'.join(terms)+']\n'
            text+='theorem checked : cases.all Trit72.accepts = true := by native_decide\n'
            text+='theorem count : cases.length = '+str(len(terms))+' := rfl\nend '+mod+'\n'
            compile(mod,text.encode());batches.append(mod);terms.clear()
        from contextlib import closing
        with closing(records(deck,sel))as inp:
            for ix,h,files in inp:
                trace=files['trace.lrat']
                if terms and size+len(trace)>(20000000 if a.batch else 11500000):flush();size=0
                ids.append(ix);trace_size+=len(trace);size+=len(trace)
                term=f'item (readSheet {ix} {h}'
                for k in ['goals.txt','core.txt','trace.lrat','tags.txt','lines.txt','extra.txt','guards.txt','words.txt']:
                    if k=='extra.txt':term+=')'
                    ref=f'trit-{ix}-{k}'
                    inputs_sha.update(f'{ref} {sha(files[k])}\n'.encode())
                    if a.batch and len(files[k])<=65536:
                        term+=' r#"'+files[k].decode()+'"#'
                    else:
                        (wd/ref).write_bytes(files[k])
                        term+=f' (include_str "{ref}")'
                terms.append(term)
                if len(terms)>=(52 if a.batch else 32):flush();size=0
            flush()
        assert ids==sel
        src=''.join('import '+m+'\n'for m in batches)+'namespace '+name+'\nopen ColumnGroup71 Trit72 Holes68.Physical\n'
        src+='set_option maxRecDepth 10000\nset_option maxHeartbeats 1000000\n'
        src+='def cases := '+' ++ '.join(m+'.cases'for m in batches)+'\n'
        src+='theorem count : cases.length = '+str(len(ids))+' := by simp [cases,'+','.join(m+'.count'for m in batches)+']\n'
        src+='theorem valid : cases.all Trit72.accepts = true := by simp [cases,'+','.join(m+'.checked'for m in batches)+']\n'
        src+='''theorem covered (p : Item) (hp : p ∈ cases) (g : List Nat)
    (mem : g∈p.sheet.goals) (a b : Nat → Bool)
    (h : squareFree p.sheet.board.holes a b) (hg : goalsMet g a b) :
    ∃w∈p.words, dominated w a b :=
  Trit72.covers p (List.all_eq_true.mp valid p hp) g mem a b h hg
#print axioms covered
end '''+name+'\n'
        compile(name,src.encode())
        if a.export:
            a.export.mkdir(exist_ok=False,parents=True)
            (a.export/'modules.txt').write_text('\n'.join(mods)+'\n')
            for f in wd.iterdir():
                if f.suffix in ('.lean','.txt','.lrat','.edges'):shutil.copyfile(f,a.export/f.name)
    check=dict(ids=ids,sources=hashes,inputs_sha=inputs_sha.hexdigest())
    file=D/(name+'.json')
    if not a.record and file.exists():assert json.loads(file.read_text())['checked']==check
    if lean:
        info=dict(checked=check,usage=usage,traces=trace_size,cpu_s=round(cpu()-start+(sum(r['cpu_s']for r in usage.values())if win else 0),3),
                  wall_s=round(time.monotonic()-wall,3),peak_lean_kib=max(x['peak_KiB']for x in usage.values()))
        if a.record:file.write_text(json.dumps(info,indent=2)+'\n')
        print(len(ids),info['cpu_s'],info['wall_s'],info['peak_lean_kib'],usage[name]['output'])
if __name__=='__main__':
    ap=argparse.ArgumentParser()
    ap.add_argument('--lean',type=Path);ap.add_argument('--record',action='store_true')
    ap.add_argument('--batch',type=int,nargs=2)
    ap.add_argument('--export',type=Path)
    opt=ap.parse_args()
    build(opt)
