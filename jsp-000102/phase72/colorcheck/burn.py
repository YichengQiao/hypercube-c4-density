"""Apply Burnside on each trit stabilizer and compare the two independent physical counts."""
from check import *
def run():
    t=cpu();s=time.monotonic()
    values=load(D/'check.json.gz')['checked']['outputs']
    compare={};fix={}
    with tempfile.TemporaryDirectory()as tmp:
        e=Path(tmp)/'burn'
        subprocess.run(['g++','-O3','-march=native','-std=c++20','-Wno-return-type',D/'burn.cpp','-o',e],check=True)
        for k in ('small','exact','dom'):
            by=load(C/(k+'.json.gz'));src=inputs(k)
            ans=values[k]['values'];previous=load(C/('n-'+k+'.gz'))['rows']
            assert list(enumerate(ans))==[(r[0],r[3])for r in previous]
            hot=[i for i,(b,n)in enumerate(zip(by,ans))if n and b[4]>1]
            packet=b''.join(h.to_bytes(8,'little')+w.to_bytes(48,'little')+
                         struct.pack('<QQ',by[i][4],ans[i])for i in hot for h,w in [src[i]])
            out=subprocess.check_output([e],input=packet)
            coeff=[n for n, in struct.iter_unpack('<Q',out)]
            assert len(hot)==len(coeff)and all(0<v<=ans[i]for i,v in zip(hot,coeff))
            fix[k]=list(map(list,zip(hot,coeff)))
            inc=sum(v-ans[i]for i,v in zip(hot,coeff))
            compare[k]=dict(total=sum(ans),orbits=sum(ans)+inc,nontrivial=len(hot),
                          positive_trits_before_reduction=sum(b[2]for b,n in zip(by,ans)if n),
                          positive_orbits=sum(bool(q) for q in ans))
    files=[D/f for f in ['burn.cpp','burn.py','check.json.gz','orbits.json']]+[C/('n-'+k+'.gz')for k in compare]
    ck=dict(stats=compare,adjustments=fix,hashes={str(f.relative_to(D.parent)):sha(f.read_bytes()) for f in files})
    stats=dict(cpu_s=cpu()-t,wall_s=time.monotonic()-s)
    dest=D/'burn.json.gz'
    if '--record'in sys.argv:dest.write_bytes(gzip.compress(json.dumps(dict(checked=ck,metrics=stats),separators=(',',':')).encode(),mtime=0))
    else:assert ck==load(dest)['checked']
    print(compare,stats)
if __name__=='__main__':run()
