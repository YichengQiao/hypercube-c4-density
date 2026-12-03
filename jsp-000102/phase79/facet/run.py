"""Near screening in batches. Cache generated low roots once per spectrum."""
from pathlib import Path
import os,sys,json,shutil,subprocess,time,struct,gzip,resource
D=Path(__file__).resolve().parent
J=D.parents[1]
sys.path.insert(0,str(J/'phase78/facet'))
import far,near
near.D=far.D=D
from near import cpu,targets,planned,sha
def prep(d,b):
    t=cpu();w=time.monotonic();d.mkdir(parents=True,exist_ok=True)
    near.compile(near.script().replace('if(is){cout.write','{cout.write'),d/'gen')
    (d/'go.cpp').write_text(near.code75().split('int main(')[0]+(D/'near.cpp').read_text())
    inc=os.environ.get('CUDA_INC','/mnt/c/Program Files/NVIDIA GPU Computing Toolkit/CUDA/v12.4/include')
    subprocess.run(['g++','-std=c++20','-O3','-march=native','-I'+str(b),'-I'+inc,str(d/'go.cpp'),'-L/usr/lib/wsl/lib','-lcuda','-o',str(d/'go')],check=True)
    (d/'129').write_bytes(gzip.decompress((J/'phase74/near129/atlas.gz').read_bytes()))
    for s in (131,132):
        rs=[g[:6] for g in near.graph(s) if any(x.bit_count()==25 for x in g[:6])]
        (d/str(s)).write_bytes(near.lines([rs]))
    hi,lo,_=near.load()
    (d/'130l').write_bytes(b''.join(struct.pack('<6I',*near.marked(r,25))for r in hi))
    (d/'130h').write_bytes(near.lines([[g[:6]for g in lo]]))
    far.build(d)
    near.save_file('prep',{n:sha(d/n)for n in ('129','130l','130h','131','132','bank')},t,w)
def go(d,b,i,pilot=False):
    ref=planned(i);q=ref['q'];t=cpu();w=time.monotonic()
    def gen(p):
        stem=d/('gen-'+'-'.join(map(str,p)));info=stem.with_suffix('.info')
        if not info.exists():
            with stem.open('wb')as f:
                z=subprocess.run([d/'gen'],input=(' '.join(map(str,p))+'\n').encode(),
                   stdout=f,stderr=subprocess.PIPE,check=True,timeout=115)
            info.write_bytes(z.stderr)
        row=list(map(int,info.read_text().split()))
        assert list(p)==row[:5] and (row[5]+row[7])*28==stem.stat().st_size
        return stem,row
    low=[];streams=[];busy=0
    with (d/'128').open('wb')as out:
        for p in targets(q):
            f,r=gen(p);low.append(r)
            with f.open('rb')as s:shutil.copyfileobj(s,out)
    print('low',low,flush=True)
    expected=6144*sum(row[5]+row[7]for row in low for a in range(5)
               if sorted(n+21+2*(a==j)for j,n in enumerate(row[:5]))==q)
    for nn,(k,root,width,high,goal) in enumerate([
        (6,'128',7,'132',expected),(6,'129',8,'131',ref['mid']),(7,'130l',6,'130h',ref['high'])]):
        tag=i*10+nn;out=d/(f'pilot{tag}.out' if pilot else f'{tag}.out')
        if pilot and nn>0:break
        lo=d/root
        if pilot:
            with lo.open('rb')as f:z=f.read(28*500)
            lo=d/'sample';lo.write_bytes(z)
        with out.open('wb')as f:
            z=subprocess.run([d/'go',str(k),b/'f.ptx',lo,str(width),str(int(pilot))],
               input=(' '.join(map(str,q))+'\n').encode()+(d/high).read_bytes(),stdout=f,
               stderr=subprocess.PIPE,timeout=180)
        if z.returncode:print(z.stderr);z.check_returncode()
        line=z.stderr.split();counts=list(map(int,line[:6]));busy+=float(line[6])
        assert len(counts)==6 and (pilot or counts[1]==goal)
        streams.append(dict(tag=tag,counts=counts,sha=sha(out)))
        print(streams[-1],busy,cpu()-t,flush=True)
    name=('pilot' if pilot else 'near')+str(i)
    near.save_file(name,dict(q=q, low=low,streams=streams),t,w)
    if '--record' in sys.argv:
        p=D/(name+'.json');r=json.loads(p.read_text());r['gpu_pass_wall']=busy
        p.write_text(json.dumps(r,indent=1)+'\n')
if __name__=='__main__':
    d,b=map(Path,sys.argv[1:3]);s=sys.argv[3]
    if s=='prep':prep(d,b)
    else:
        i=int(s)
        if '--far'not in sys.argv:go(d,b,i,'--pilot'in sys.argv)
        if '--near'not in sys.argv and '--pilot'not in sys.argv:
            sys.argv+=['--reuse']
            far.make(d,i)
            if i!=11:far.scan(d,b,i)

