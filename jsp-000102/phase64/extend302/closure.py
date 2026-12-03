"""Rebuild the 316 dominating odd parents and certify every allowable deletion at every placement."""
from pairs import *
from physical import from_bank
from collections import Counter
from math import comb

def audit(data):
    L,_,_=sources();parents=[from_bank(w) for w in data['banks']]
    for row in data['rows']:
        F=L[row['id']];B=from_bank(row['word'])
        p=next(islice(permutations(range(7)),row['pi'],None))
        base=relocate(parents[row['parent']],p,row['translation']);assert B<=base
        info=describe(B,7);assert info['directions']==quota and info['squares'][4]==0
        g,m=glue(F,B);assert m==row['matching'] and describe(g,8)==row['physical']
    mm=min(r['matching'] for r in data['rows'])
    j=next(r['id'] for r in data['rows'] if r['matching']==mm)
    F=L[j];B=from_bank(data['rows'][j]['word']);G,m=glue(F,B);assert m==mm and G==load('best.edges') and B==load('best296.edges')

def run(record):
    t0=time.monotonic();c0=time.process_time();L,mothers,_=sources()
    prefix=(str(len(mothers))+'\n'+'\n'.join(bankrow(as_bank(g)) for g in mothers)).encode()
    with tempfile.TemporaryDirectory() as td:
        t=Path(td);compile(D/'orbit.cpp',t/'orbit');compile(D/'complete.cpp',t/'complete')
        header,*lines=subprocess.check_output([t/'orbit'],input=prefix).splitlines()
        visits,count=map(int,header.split());assert visits==len(mothers)*sum(comb(128,j) for j in range(5))
        banks=[list(map(int,s.split())) for s in lines];assert len(banks)==count==len(set(map(tuple,banks)))
        inputs=(f'{len(L)} {len(banks)}\n'+'\n'.join(bankrow(as_bank(g)) for g in L)+'\n'+'\n'.join(bankrow(g) for g in banks)).encode()
        output=subprocess.check_output([t/'complete'],input=inputs).splitlines()
    # Independent direction assignment and deletion multiplicities.
    expected=0;placements=0;hist=Counter()
    for w in banks:
        p=[u.bit_count() for u in w];info=describe(from_bank(w),7)
        assert sum(info['squares'][::2])==0;hist[sum(p)]+=1
        for perm in permutations(range(7)):
            if all(p[perm[i]]>=quota[i] for i in range(7)):
                ways=1
                for i in range(7):ways*=comb(p[perm[i]],quota[i])
                expected+=128*ways;placements+=128
    rows=[];best=None
    for l in output:
        j,m,count,num,nodes,ix,pi,tr,*w=map(int,l.split())
        assert j==len(rows) and count==placements and num==expected
        G,exact=glue(L[j],from_bank(w));assert m==exact
        rows.append(dict(id=j,matching=m,placements=count,completions=num,nodes=nodes,parent=ix,pi=pi,translation=tr,word=w,physical=describe(G,8)))
        if best is None or m<best[0]:best=m,G,from_bank(w)
    if record:
        save('best.edges',best[1]);save('best296.edges',best[2])
    out=json.loads(json.dumps(dict(visits=visits,banks=banks,parent_sizes=hist,rows=rows)))
    audit(out);c=resource.getrusage(resource.RUSAGE_CHILDREN)
    cost=dict(cpu_seconds=round(time.process_time()-c0+c.ru_utime+c.ru_stime,3),wall_seconds=round(time.monotonic()-t0,3),
              peak_kib=max(c.ru_maxrss,resource.getrusage(resource.RUSAGE_SELF).ru_maxrss))
    f=D/'closure.json'
    if record:f.write_text(json.dumps(dict(checked=out,cost=cost),indent=1)+'\n')
    else:assert out==json.loads(f.read_bytes())['checked']
    print(out['parent_sizes'],sum(r['completions'] for r in rows),best[0],cost)

if __name__=='__main__':
    if '--full' in sys.argv or '--record' in sys.argv:run('--record' in sys.argv)
    else:audit(json.loads((D/'closure.json').read_bytes())['checked']);print('20 physical minima witnesses verified')
