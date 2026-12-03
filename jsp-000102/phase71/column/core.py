"""Convert grouped DRAT proofs to compact LRAT and check their own physical semantics."""
from label import *
import shutil
BRIDGE=J/'phase68/h11sat'
BANKS=[(0,60),(60,300),(300,1055)]
PARTS=[(0,4),(4,60),(60,300),(300,332),(332,1055)]
def records(a,b):
    for l,r in (PARTS if (a,b)==(0,1055)else [(a,b)]):
        n=l
        with gzip.open(D/f'cores-{l}-{r}.jsonl.gz','rt')as f:
            for s in f:
                yield s
                n+=1
        assert n==r
def datafiles(a,b):
    return [(a0,b0)for a0,b0 in BANKS if a0<b and b0>a]
def refs():
    rows=[]
    for lo,hi in BANKS:rows+=read(D/f'bank-{lo}-{hi}.json.gz')['checked']
    assert len(rows)==1055 and sorted(r[0]for r in rows)==list(range(1055)) and all(r[-2]is False for r in rows)
    return rows
def chart(h,q):
    n,cs,_=formula(h,q)
    doc=(f'p cnf {n} {len(cs)}\n'+''.join(' '.join(map(str,r))+' 0\n'for r in cs)).encode()
    return n,cs,doc
def convert(a,b):
    sys.path.insert(0,str(J/'phase61/shore'))
    from compact import compact
    start=cpu();t=time.monotonic();inp=inputs();bank=refs()
    output=D/f'cores-{a}-{b}.jsonl.gz'
    traces=0;rows=[]
    with tempfile.TemporaryDirectory()as wd,gzip.open(output,'wt',compresslevel=6)as out:
        wd=Path(wd)
        subprocess.run(['gcc','-O2',J.parent/'proof/q6_recheck/drat-trim.c','-o',wd/'cc'],check=True,capture_output=True)
        for lo,hi in datafiles(a,b):
            with gzip.open(D/f'drat-{lo}-{hi}.jsonl.gz','rt')as src:
                for pos in range(lo,min(b,hi)):
                    line=next(src)
                    if pos<a:continue
                    answer,trace=json.loads(line);assert answer is False
                    ix,h0,m,csha,_,psha=bank[pos]
                    h,q=inp[ix];n,cs,doc=chart(h,q)
                    assert hex(h)==h0 and m==len(q) and csha==sha(doc) and psha==sha(trace.encode())
                    (wd/'f').write_bytes(doc);(wd/'p').write_bytes(trace.encode())
                    p=subprocess.run([wd/'cc','f','p','-L','prof'],check=True,cwd=wd,capture_output=True)
                    assert b's VERIFIED' in p.stdout
                    files=compact(doc,(wd/'prof').read_bytes());traces+=len(files['dense.lrat'])
                    out.write(json.dumps([ix,files['core.ids'].decode(),files['dense.lrat'].decode()],separators=(',',':'))+'\n')
                    rows.append([ix,len(files['core.ids'].splitlines()),len(files['dense.lrat'])])
    print('conversion cpu',round(cpu()-start,3),'wall',round(time.monotonic()-t,3),'traces',traces,'compressed',output.stat().st_size,'largest',max(r[2]for r in rows),flush=True)
def path(kind,p):return subprocess.check_output(['wslpath',kind,str(p)],text=True).strip()
def build(a):
    start=cpu();wall=time.monotonic();lean=a.lean.resolve()if a.lean else None;win=lean and lean.suffix=='.exe'
    root=path('-u',subprocess.check_output(['python.exe','-c','import tempfile;print(tempfile.gettempdir())'],text=True).strip())if win else None
    deck=inputs();proof=refs();mods=[];usage={};hashes={};trace_size=0;ids=[];args=None
    name=f'Grouped71_{a.start}_{a.stop}'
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
        for f in [BRIDGE/'Check68.lean',J/'phase63/localproof/LocalCaps63.lean',BRIDGE/'Bridge68.lean',D/'ColumnGroup71.lean']:
            compile(f.stem,f.read_bytes())
        batches=[];terms=[];inputs_sha=hashlib.sha256();size=0
        def flush():
            if not terms:return
            mod=name+'Batch'+str(len(batches))
            text='import ColumnGroup71\nnamespace '+mod+'\nopen ColumnGroup71\ndef cases : List Sheet := [\n'+',\n'.join(terms)+']\n'
            text+='theorem checked : cases.all certifiedSheet = true := by native_decide\n'
            text+='theorem count : cases.length = '+str(len(terms))+' := rfl\nend '+mod+'\n'
            compile(mod,text.encode());batches.append(mod);terms.clear()
        from contextlib import closing
        with closing(records(a.start,a.stop))as inp:
            for i,r in enumerate(inp,a.start):
                ix,rows,trace=json.loads(r);h,profiles=deck[ix]
                n,cs,doc=chart(h,profiles);assert proof[i][:4]==[ix,hex(h),len(profiles),sha(doc)]
                if terms and size+len(trace)>(2500000 if a.stop==4 else 18000000):flush();size=0
                ids.append(ix);trace_size+=len(trace);size+=len(trace)
                ids0=[int(k)for k in rows.split()]
                assert ids0==sorted(set(ids0)) and 1<=ids0[0] and ids0[-1]<=len(cs)
                files=labels(h,profiles,n,cs,rows)
                files.update({'core.txt':lines(cs[k-1]for k in ids0),'trace.lrat':trace.encode()})
                term=f'readSheet {ix} {h}'
                for k in ['goals.txt','core.txt','trace.lrat','tags.txt','lines.txt']:
                    ref=f'group-{ix}-{k}';(wd/ref).write_bytes(files[k])
                    inputs_sha.update(f'{ref} {sha(files[k])}\n'.encode())
                    term+=f' (include_str "{ref}")'
                terms.append(term)
                if len(terms)>=32:flush();size=0
            flush()
        assert len(ids)==a.stop-a.start
        src=''.join('import '+m+'\n'for m in batches)+'namespace '+name+'\nopen ColumnGroup71 Holes68.Physical\n'
        if a.stop==1055:src+='set_option maxRecDepth 10000\nset_option maxHeartbeats 1000000\n'
        src+='def cases := '+' ++ '.join(m+'.cases'for m in batches)+'\n'
        src+='theorem count : cases.length = '+str(len(ids))+' := by simp [cases,'+','.join(m+'.count'for m in batches)+']\n'
        src+='theorem valid : cases.all certifiedSheet = true := by simp [cases,'+','.join(m+'.checked'for m in batches)+']\n'
        src+='''theorem noPhysicalSheet (p : Sheet) (hp : p ∈ cases) (g : List Nat)
    (hg : g ∈ p.goals) (a b : Nat → Bool) (h : squareFree p.board.holes a b) : ¬goalsMet g a b :=
  excludes p (List.all_eq_true.mp valid p hp) g hg a b h
#print axioms noPhysicalSheet
end '''+name+'\n'
        compile(name,src.encode())
        if a.export:
            a.export.mkdir(exist_ok=False,parents=True)
            (a.export/'modules.txt').write_text('\n'.join(mods)+'\n')
            for f in wd.iterdir():
                if f.suffix in ('.lean','.txt','.lrat'):shutil.copyfile(f,a.export/f.name)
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
    ap.add_argument('start',type=int);ap.add_argument('stop',type=int)
    ap.add_argument('--lean',type=Path);ap.add_argument('--record',action='store_true')
    ap.add_argument('--convert',action='store_true');ap.add_argument('--export',type=Path)
    opt=ap.parse_args()
    if opt.convert:
        for u,v in (PARTS if (opt.start,opt.stop)==(0,1055) else [(opt.start,opt.stop)]):convert(u,v)
    if opt.lean or opt.export:build(opt)

