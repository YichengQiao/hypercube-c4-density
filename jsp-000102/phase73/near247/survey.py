"""All projected three-part quota and hole tests for a 13/247 side."""
from spectra import *
import argparse,subprocess,sys,hashlib,resource,tempfile,time
D=Path(__file__).resolve().parent
P=J/'phase71/column'
sys.path.insert(0,str(P))
from scan import cpu,sha,scan_input,read
def prepare(w):
    Q,header,_=scan_input(247)
    bank=sorted(set(z for z,far in catalogue()))
    assert all(list(z)in Q for z in bank)
    quota=header[:1]
    for n in (131,132):
        book=read(J/f'phase64/census/atlas{n}.json.gz')['graphs']
        variants=set()
        for row in book:
            e=[w.bit_count()for w in row[:6]]
            for i,v in enumerate(e):
                if v>=23:variants.add((0xffffffff^row[i],*(e[:i]+e[i+1:])))
        quota.append(str(len(variants)))
        quota.extend(' '.join(map(str,x))for x in sorted(variants))
    for z in range(36,42):
        seq=[t for t in bank if t[0]==z]
        payload=quota+header+[str(len(seq))]+[' '.join(map(str,r))for r in seq]
        (w/f'input{z}').write_text('\n'.join(payload)+'\n')
    kernel=(P/'quota.cpp').read_text().split('using M=',1)[1].replace('holes>8','holes>9')
    init,rest=kernel.split(' int n;if(scanf("%d",&n)!=1)return 2;\n for(int ix=0;',1)
    init='namespace Q { using M='+init.replace('int main(){','int load(){')+'return 0;}'
    fn='bool ok(W h,const std::array<int,6>&e){ int fail=-1;'+rest.split('int fail=-1;',1)[1].split('if(fail<0)printf',1)[0]+'return fail<0;} }'
    src=(P/'scan.cpp').read_text()
    src=src.replace('int main(int argc,char**argv){',init+'\n'+fn+'\nint main(int argc,char**argv){ if(Q::load())abort(); long raw=0,least=0,pass=0;')
    src=src.replace('if(ok){printf', '''if(!ok)continue;
                   ++raw;
                   for(int i=0;i<5;i++)if(p.d[i]==p.d[5]){
                       int s=std::popcount(H & Q::sub[i][0]);
                       if(s<k||13-s<k)ok=false;
                   }
                   if(!ok)continue;
                   ++least;
                   if(!Q::ok(H,p.d))continue;
                   ++pass;
                   if(ok){printf''')
    src=src.replace('total+=placements;', 'total+=placements;fprintf(stderr,"prune %ld %ld %ld\\n",raw,least,pass);')
    cl=w/'scan.cpp';cl.write_text('#include<bits/stdc++.h>\n'+src)
    for s,b in [(cl,w/'scan'),(J/'phase71/five/orbits.cpp',w/'ob')]:
        subprocess.run(['g++','-O3','-march=native','-std=c++20',s,'-o',b],check=True)
def stage(o):
    start=cpu()
    with tempfile.TemporaryDirectory()as tmp:
        w=o.work or Path(tmp)
        if not (w/'ob').exists():
            w.mkdir(exist_ok=True);prepare(w)
        for z in o.z:
            begin=cpu();inp=(w/f'input{z}').read_bytes()
            batch=subprocess.run([w/'scan','247']+(['0']if o.count else []),input=inp,capture_output=True,check=True,timeout=o.timeout)
            diag=batch.stderr.decode().splitlines()
            n=batch.stdout.count(b'\n')
            print(z,diag,n,cpu()-begin,flush=True)
            if o.count:continue
            out=subprocess.check_output([w/'ob'],input=batch.stdout,timeout=o.timeout)if n else b''
            rows=[list(map(int,line.split()))for line in out.splitlines()]
            assert sum(row[1]for row in rows)==n
            report=dict(checked=dict(diag=diag,params=sha(inp),roots=sha(batch.stdout),out=sha(out),rows=rows),
                        cpu_s=round(cpu()-begin,3),peak_kib=resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss)
            f=D/f'{z}.json.gz'
            if o.record:f.write_bytes(gzip.compress(json.dumps(report,separators=(',',':')).encode(),mtime=0))
            assert report['checked']==read(f)['checked']
            print(z,len(rows),cpu()-begin,flush=True)
    print('CPU',cpu()-start)
if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('z',type=int,nargs='+')
    p.add_argument('--timeout',type=int,default=30)
    p.add_argument('--work',type=Path)
    for k in ('count','record'):p.add_argument('--'+k,action='store_true')
    stage(p.parse_args())
