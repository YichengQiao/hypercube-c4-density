"""Independent physical verification of the emitted 15-edge catalogues and their union."""
from itertools import combinations
from pathlib import Path
import hashlib,json,subprocess,resource,sys,tempfile,time
P=Path(__file__).resolve().parent
def sha(b):return hashlib.sha256(b).hexdigest()
def build():
    inc={};const=[[0,0]for _ in range(8)];axes=[0]*8;k=0
    for i,j in combinations(range(8),2):
        for x in range(256):
            if x&((1<<i)|(1<<j)):continue
            m=1<<k;k+=1
            for a,b in ((i,j),(j,i)):
                for y in (x,x^(1<<b)):
                    key=8*y+a;inc[key]=inc.get(key,0)|m
            for a in range(8):
                if a in (i,j):axes[a]|=m
                else:const[a][(x>>a)&1]|=m
    assert k==1792 and len(inc)==1024 and all(h.bit_count()==7 for h in inc.values())
    return inc,const,axes
def inspect(v,base,data,key,geo):
    inc,side,axes=geo
    files=json.loads((base/'geo.json').read_bytes())['data'];allw=set();N=0
    for k,(rows,digest,flag) in files.items():
        src=(data/k).read_bytes()
        assert sha(src)==digest and src.count(b'\n')==rows
        n,a=(7,int(k[1:])) if v==1 else tuple(map(int,k[1:].split('_')))
        for r in src.splitlines():
            w=set(map(int,r.split()));assert len(w)==len(r.split())==15
            z=0
            for e in w:z^=inc[e]
            assert z.bit_count()==57 and min((z&b).bit_count()for b in axes)==v
            # Check the designated split from the source filename even if
            # a later writer rotates the cube or swaps the horizontal shores.
            for j in (7,0,1,2,3,4,5,6):
                if (z&axes[j]).bit_count()!=v or any(e%8==j for e in w):continue
                q=1<<(j+3);U={e for e in w if not e&q};V={e^q for e in w if e&q}
                if len(U^V)!=v:continue
                if any(len(S)==n and (z&side[j][h]).bit_count()==a for h,S in enumerate([U,V])):
                    break
            else:raise AssertionError((v,n,a,w))
            allw.add(r);N+=1
    ws=sorted(allw) if v==1 else (data/'all.txt').read_bytes().splitlines()
    assert len(ws)==len(set(ws)) and set(ws)<=allw
    extra=sorted(allw-set(ws))
    # Physical signatures of the final list come first. Every dropped raw
    # word must equal an earlier final word up to a real cube isometry.
    out=subprocess.check_output([key],input=b''.join(f'{v} 15 '.encode()+row+b'\n'for row in ws+extra))
    ks=list(map(int,out.split()));assert len(ks)==len(allw) and max(ks)<len(ws)
    cur=K=T=0
    for b in json.loads((base/'field.json').read_bytes())['rows']:
        assert b['start']==cur and b['words']>0
        assert sha(b'\n'.join(ws[cur:cur+b['words']])+b'\n')==b['hashes'][0]
        cur+=b['words'];K+=b['masks'];T+=sum(len(row)-1 for row in b['tail'])
        assert [(i,len(m))for i,*m in b['tail']]==[(i,n)for i,n,_ in b.get('deep',[])]
    assert cur==len(ws)
    return dict(v=v,rows=N,literal=len(allw),terminal=cur,classes=len(set(ks)),roles=K,deep=T,assignment_sha=sha(out))
if __name__=='__main__':
    assert sys.argv[2] in ['unit','three']
    if not __debug__:raise RuntimeError('Use with assertions enabled')
    t=time.monotonic()
    blocks=[]
    with tempfile.TemporaryDirectory()as td:
        key=Path(td)/'key';src=P.parent/'phase82/mid/key.cpp'
        tmp=Path(td)/'key.cpp'
        tmp.write_text(src.read_text().replace(',55>',',57>').replace('fs.size()==55','fs.size()==57'))
        subprocess.run(['g++','-I',src.parent,'-std=c++20','-O3','-march=native',tmp,'-o',key],check=True)
        geo=build()
        for i,(v,base)in enumerate([(1 if sys.argv[2]=='unit' else 3,P/sys.argv[2])],1):
            blocks.append(inspect(v,base,Path(sys.argv[i]),key,geo))
            print(blocks[-1],flush=True)
    p=P/sys.argv[2]/'audit.json'
    r=resource.getrusage(resource.RUSAGE_CHILDREN)
    result=dict(checked=blocks,cpu=time.process_time()+r.ru_utime+r.ru_stime,wall=time.monotonic()-t,
                peak_kib=max(r.ru_maxrss,resource.getrusage(resource.RUSAGE_SELF).ru_maxrss))
    if '--record'in sys.argv:p.write_text(json.dumps(result,indent=2)+'\n')
    else:assert json.loads(p.read_bytes())['checked']==blocks
    print(result['cpu'],result['wall'],result['peak_kib'])
