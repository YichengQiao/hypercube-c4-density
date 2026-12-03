"""One physical hole and quota catalogue per minimal column."""
from pathlib import Path
import sys,tempfile,argparse,resource,subprocess,gzip,json,time,hashlib
D=Path(__file__).resolve().parent
J=D.parents[1]
sys.path[:0]=[str(J/'phase72/far'),str(J/'phase69/middle')]
from profiles import stats
from scan import cpu,inputs
def specs():
    from itertools import combinations_with_replacement,permutations
    g=stats()[0];qs=set()
    for a,b in combinations_with_replacement(g,2):
        for t in set(permutations(b)):
            q=tuple(sorted(85-x-y for x,y in zip(a,t)))
            if q[0]>=35 and q[5]<=45 and sum(q[2:])<=170:qs.add(q)
    return sorted(qs)
def prepare(wd):
    _,_,_,caps,_=inputs()
    high={n:[m for m,*_ in json.loads(gzip.decompress((J/f"phase64/census/atlas{n}.json.gz").read_bytes()))["crossing_masks"] if 7<=m.bit_count()<=9]for n in (131,132)}
    base=[caps.read_text().strip()]
    hea=base+[str(len(high[n]))+' '+' '.join(map(str,high[n]))for n in (131,132)]
    quota=base[:]
    for n in (131,132):
        book=json.loads(gzip.decompress((J/f'phase64/census/atlas{n}.json.gz').read_bytes()))['graphs']
        variants=set()
        for row in book:
            e=[w.bit_count()for w in row[:6]]
            for i,v in enumerate(e):
                if v>=23:variants.add((0xffffffff^row[i],*(e[:i]+e[i+1:])))
        quota.append(str(len(variants)))
        quota.extend(' '.join(map(str,r))for r in sorted(variants))
    for z in [35,36,37]:
        sub=[t for t in specs()if t[0]==z]
        txt=quota+hea+[str(len(sub))]+[' '.join(map(str,r))for r in sub]
        (wd/f'input{z}').write_text('\n'.join(txt)+'\n')
    sd=J/'phase71/column'
    qsrc=(sd/'quota.cpp').read_text().split('using M=',1)[1].replace('holes>8','holes>9')
    init,rest=qsrc.split(' int n;if(scanf("%d",&n)!=1)return 2;\n for(int ix=0;',1)
    init='namespace Q { using M='+init.replace('int main(){','int load(){')+'return 0;}'
    check='bool ok(W h,const std::array<int,6>&e){ int fail=-1;'+rest.split('int fail=-1;',1)[1].split('if(fail<0)printf',1)[0]+'return fail<0;} }'
    src=(sd/'scan.cpp').read_text().replace('247','246').replace('1235','1230')
    src=src.replace('int main(int argc,char**argv){',init+'\n'+check+'\nint main(int argc,char**argv){ if(Q::load())abort(); long raw=0,least=0,pass=0;')
    src=src.replace('bool counts=argc>2;','bool counts=false;int pick=atoi(argv[2]);').replace('if(ordinary[k]', 'if(k!=pick && k!=13-pick)continue; if(ordinary[k]')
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
    client=wd/'scan.cpp';client.write_text('#include<bits/stdc++.h>\n'+src)
    subprocess.run(['g++','-O3','-march=native','-std=c++20',client,'-o',wd/'scan'],check=True)
    subprocess.run(['g++','-O3','-march=native','-std=c++20',J/'phase71/five/orbits.cpp','-o',wd/'ob'],check=True)
def digest(x):return hashlib.sha256(x).hexdigest()
def one(wd,z,record):
    t=cpu();params=(wd/'input37').read_bytes()
    raw=subprocess.run([wd/'scan','246',str(z)],input=params,capture_output=True,check=True,timeout=55)
    print(z,cpu()-t,len(raw.stdout),raw.stderr.decode(),flush=True)
    ans=subprocess.check_output([wd/'ob'],input=raw.stdout,timeout=35)
    rows=[list(map(int,l.split()))for l in ans.splitlines()]
    assert sum(v[1]for v in rows)==raw.stdout.count(b'\n')
    ck=dict(input=digest(params),first=digest(raw.stdout),diag=raw.stderr.decode().splitlines(),
            final=digest(ans),rows=rows)
    print(z,len(rows),cpu()-t,flush=True)
    fn=D/f'{z}.json.gz'
    if record:fn.write_bytes(gzip.compress(json.dumps(dict(checked=ck,cpu_s=cpu()-t),separators=(',',':')).encode(),mtime=0))
    else:assert ck==json.loads(gzip.decompress(fn.read_bytes()))['checked']
def main(o):
    start=cpu()
    with tempfile.TemporaryDirectory()as t:
        wd=o.objects or Path(t)
        if not (wd/'ob').exists():
            wd.mkdir(exist_ok=True)
            prepare(wd)
        for z in o.z:one(wd,z,o.record)
    print('cpu seconds',cpu()-start)
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('z',nargs='*',type=int,default=[4,5])
    p.add_argument('--objects',type=Path);p.add_argument('--record',action='store_true')
    main(p.parse_args())
