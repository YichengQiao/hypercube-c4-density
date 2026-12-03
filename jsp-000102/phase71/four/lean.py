"""On-demand LRAT generation for *full* clause sets, including the projection blocks."""
from barm import *
from final import formula
import argparse,shutil,time
from functools import lru_cache
sys.path.insert(0,str(J/'phase61/shore'))
from compact import compact
SH=J/'phase68/h11sat'
sample=[0,47,48,834,835,2765,2766,2785]
@lru_cache(5)
def shard(name):return read(D/(name+'.json.gz'))['checked']
@lru_cache(3)
def refs(p):return cases(p)
def instance(ix):
    assert 0<=ix<2786
    if ix<835:
        p,i=(39,ix)if ix<48 else (41,ix-48)
        name='models39' if p==39 else f'models41-{i//100:02}'
        rec=shard(name)[i%100]
        src,k,h,q=refs(p)[i];assert (src,k,hex(h),q)==(rec['id'],rec['k'],rec['h'],rec['q'])
        nv,c=model(h,q)
        for w in rec['models']:
            v=int(w,16);physical(v,h,q);c.append(block(v))
        key,sealed,proof=[p,i,src,*q],rec['sha'],rec['proof']
    elif ix<2766:
        i=ix-835;s,j=divmod(i,100)
        src,k,h,q=refs(40)[i]
        a,ms=shard(f'B{s:02}')[j]
        b,sealed,proof=shard(f'proof{s:02}')[j]
        assert a==b==src
        nv,c=model(h,q)
        c.extend(blockB(int(w,16))for w in ms)
        key=[40,i,src,*q]
    else:
        i=ix-2766
        src,r=shard('geometry40')['cases'][i]
        a,n,m,sealed,_,proof=shard('final40')[i]
        nv,c=formula(r);assert a==src and nv==n and len(c)==m
        key=[40,i,246+r[6]];h=r[0]+(r[1]<<32)
    raw=(f'p cnf {nv} {len(c)}\n'+''.join(' '.join(map(str,x))+' 0\n'for x in c)).encode()
    assert sha(raw)==sealed
    return raw,proof,h,key
def generate(wd,t,indices):
    catalog=[];packets=[]
    for ix in indices:
        b,proof,h,key=instance(ix)
        (t/'f').write_bytes(b);(t/'p').write_text(proof)
        run=subprocess.run([t/'c','f','p','-L','lrat'],cwd=t,capture_output=True,check=True)
        assert b's VERIFIED'in run.stdout
        out=compact(b,(t/'lrat').read_bytes())
        label=f'four71-{ix}-'
        for k,v in out.items():(wd/(label+k)).write_bytes(v)
        catalog.append([ix,sha(b),len(proof),{k:[sha(v),len(v)]for k,v in out.items()}])
        args=' '.join(f'(include_str "{label}{k}")'for k in ('full.txt','core.txt','core.ids','dense.lrat'))
        packets.append(f'packet {ix} {h} {key} '+args)
    name='Four71Batch'+str(indices[0])
    code='import Check68\nnamespace '+name+'\nopen Holes68\ndef boards : List Board := [\n'+',\n'.join(packets)+']\n'
    code+='''theorem valid : boards.all checked = true := by native_decide
theorem impossible (p : Board) (h : p ∈ boards) (v : Nat → Bool) : ¬ Sat v p.full :=
  fullUnsat p (List.all_eq_true.mp valid p h) v
#print axioms impossible
'''
    (wd/(name+'.lean')).write_text(code+'end '+name+'\n',encoding='utf-8')
    return name,catalog
def main():
    p=argparse.ArgumentParser()
    p.add_argument('--lean',required=True,type=Path)
    g=p.add_mutually_exclusive_group()
    g.add_argument('--full',action='store_true')
    g.add_argument('--start',type=int)
    p.add_argument('--count',type=int,default=1)
    p.add_argument('--batch',type=int,default=8)
    p.add_argument('--record',action='store_true')
    args=p.parse_args()
    ids=list(range(2786))if args.full else (sample if args.start is None else list(range(args.start,args.start+args.count)))
    assert ids and min(ids)>=0 and max(ids)<2786 and 1<=args.batch<=16
    label='full'if args.full else ('sample'if args.start is None else f'{ids[0]}-{ids[-1]}')
    exe=args.lean.resolve();win=str(exe).endswith('.exe')
    ver=subprocess.check_output([exe,'--version'],text=True).strip()
    assert '4.19.0,'in ver and '6caaee842e94'in ver
    conv=lambda p:subprocess.check_output(['wslpath','-w',str(p)],text=True).strip()
    folder=None
    if win:
        temp=subprocess.check_output(['python.exe','-c','import tempfile;print(tempfile.gettempdir())'],text=True).strip()
        folder=subprocess.check_output(['wslpath','-u',temp],text=True).strip()
    before=cpu();start=time.monotonic()
    with tempfile.TemporaryDirectory(dir=folder) as tmp,tempfile.TemporaryDirectory() as td:
        wd=Path(tmp);t=Path(td);driver=SH/'compile.py'
        subprocess.run(['gcc','-O2',J.parent/'proof/q6_recheck/drat-trim.c','-o',t/'c'],check=True,capture_output=True)
        shutil.copyfile(SH/'Check68.lean',wd/'Check68.lean')
        cmd=['python.exe',conv(driver),conv(exe),conv(tmp)]if win else[sys.executable,'-B',driver,exe,tmp]
        sources={};metrics={};rows=[]
        def build(name):
            sources[name]=sha((wd/(name+'.lean')).read_bytes())
            metrics.update(json.loads(subprocess.check_output(cmd+[name],text=True)))
        build('Check68')
        for s in range(0,len(ids),args.batch):
            name,catalog=generate(wd,t,ids[s:s+args.batch])
            build(name);rows+=catalog
            print(name,len(rows),metrics[name],flush=True)
            for pattern in ('four71-*',name+'.*'):
                for f in wd.glob(pattern):f.unlink()
    total=cpu()-before+int(win)*sum(s['cpu_s']for s in metrics.values())
    cost=dict(cpu_s=round(total,3),wall_s=round(time.monotonic()-start,3),maxLeanKiB=max(s['peak_KiB']for s in metrics.values()))
    file=D/f'lean-{label}-b{args.batch}.json.gz';ck=dict(rows=rows,sources=sources)
    if args.record:file.write_bytes(gzip.compress(encode(dict(checked=ck,metrics=metrics,version=ver,**cost)),mtime=0))
    elif file.exists():assert ck==read(file)['checked']
    print(len(rows),cost)
if __name__=='__main__':main()
