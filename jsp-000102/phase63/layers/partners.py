"""Two freely trimmed square-free spin layers. Certify every A-compatible alignment in this sample."""
from cuts import P,ED,DIR,IDX,bank,join,read,SQ
from collections import Counter
from random import Random
from pathlib import Path
import subprocess,time,resource,sys,tempfile,json
def perm(g,p):
    m=[sum((1<<p[d]) for d in range(7) if x>>d&1) for x in range(128)]
    return {IDX[tuple(sorted((m[ED[i][0]],m[ED[i][1]])))] for i in g}
def generate():
    rng=Random(63027);groups={e:[] for e in [298,299,300]}
    for row in (P/'spin-parents.txt').read_text().splitlines():
        _,e,h,_,po,b,*ds=row.split();e,h,po=map(int,(e,h,po));b=list(map(int,b))
        base={k for k,(x,y) in enumerate(ED) if ((x%(x^y)).bit_count()^b[x]^b[y])&1}
        assert len(base)==po and not any(set(q)<=base for q in SQ)
        ref=base-{IDX[n//8,n//8^(1<<(n%8))] for n in map(int,ds)}
        spec=list(map(int.bit_count,bank(ref)));order=sorted((d for d in range(7) if d!=h),key=lambda d:(spec[d],d))+[h]
        p=[order.index(k) for k in range(7)];quota=[sum(DIR[x]==d for x in base)-spec[d] for d in range(7)]
        for _ in range(4):
            rem={v for d,t in enumerate(quota) for v in rng.sample(sorted(k for k in base if DIR[k]==d),t)}
            g=perm(base-rem,p)
            if g not in groups[e]:groups[e].append(g)
    return groups
def run(record):
    st=time.monotonic();ct=time.process_time();groups=generate();rows=[]
    with tempfile.TemporaryDirectory() as t:
        exe=Path(t)/'scan';subprocess.run(['g++','-O3','-std=c++20','-mpopcnt',str(P/'cut_opt.cpp'),'-o',str(exe)],check=True)
        for a,b in [(298,300),(299,299)]:
            A,B=groups[a],groups[b];words=[bank(g) for g in A+B]
            raw=f'{len(A)} {len(B)}\n'+'\n'.join(' '.join(map(str,k)) for k in words)+'\n'
            nu,i,j,tr,terms,perms,*p=map(int,subprocess.check_output([exe],input=raw.encode()).split())
            assert perms==36 and terms==36*128*len(A)*len(B)
            L,U=A[i],perm(B[j],p)
            assert sorted(x.bit_count()+y.bit_count() for x,y in zip(bank(L),bank(U)))==[85]*6+[88]
            full=join(L,U,7,tr);assert len(full)==598+128-nu
            dest=f'glued-{a}-{b}'
            if record:(P/(dest+'.edges')).write_text(''.join(f'{x} {y}\n' for x,y in sorted(full)))
            else:assert full==read(dest)
            rows.append(dict(shore_sizes=[a,b],sample=[len(A),len(B)],alignments=terms,matching=nu,
                             cross=128-nu,total=len(full),witness=[i,j,tr,p]))
    out=dict(rows=rows);dest=P/'partners.json'
    if record:
        u=resource.getrusage(resource.RUSAGE_CHILDREN)
        dest.write_text(json.dumps(dict(checked=out,cpu=round(time.process_time()-ct+u.ru_utime+u.ru_stime,3),
             wall=round(time.monotonic()-st,3),peak_KiB=max(u.ru_maxrss,resource.getrusage(resource.RUSAGE_SELF).ru_maxrss)),indent=1)+'\n')
    else:assert out==json.loads(dest.read_bytes())['checked']
    print(rows)
if __name__=='__main__':run('--record' in sys.argv)
