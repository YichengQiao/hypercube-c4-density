from halves import *
from functools import cache
sys.path.insert(0,str(F/'census'))
from terminal import stabilizer
def orbits(root,boardrows):
    masks={int(h,16):int(gap) for i,h,gap in boardrows if int(i)==root}
    maps=stabilizer(roots[root]);seen=set();rows=[]
    for h in sorted(masks):
        if h in seen:continue
        vs=[v for v in range(64) if h>>v&1]
        orb={sum(1<<f[v] for v in vs) for f in maps}
        assert all(masks.get(x)==masks[h] for x in orb) and not(seen&orb)
        seen|=orb;rows.append((h,len(orb),masks[h]))
    assert seen==set(masks)
    return rows
@cache
def ts(root,h,tol):
    out=[]
    for ci,(tri,cells) in enumerate(zip(L.triples,L.chart(roots[root]))):
        terms=[]
        for w,p,where,mp in cells:
            m=L.bit8(h,where);terms.append((w,m,p,mp))
        goal=tuple(43 if x<3 else 39 for x in tri);gap=sum(caps[w][m] for w,m,p,mp in terms)-85-sum(goal)
        if gap<=tol:out.append((goal,gap,terms))
    return out
def setup(root):
    path=D/f'root{root}-allowed.txt.gz'
    rows=orbits(root,(l.split() for l in gzip.decompress(path.read_bytes()).splitlines()))
    print('root',root,'orbits',len(rows),collections.Counter(z for h,n,z in rows),flush=True)
    wanted=set()
    for h,n,gap in rows:
        for goal,delta,terms in ts(root,h,gap):
            for w,m,p,mp in terms:wanted.add((w,m,delta))
    print('queries',len(wanted),collections.Counter(z for w,m,z in wanted),flush=True)
    return rows,wanted
from propagate302 import Table,scatter,local,counts,good_sums
import subprocess as sp
import terminal as primary
def tables(wanted):
    selected=sorted({(w,h) for w,h,g in wanted if g==0})
    data=[f'{w} {h} {caps[w][h]} 1' for w,h in selected]
    with tempfile.TemporaryDirectory() as tmp:
        exe=Path(tmp)/'catalog'
        sp.run(['g++','-O3','-march=native','-std=c++20',F/'censuscheck/conditional.cpp','-o',exe],check=True)
        r=sp.check_output([exe],input=(str(len(data))+'\n'+'\n'.join(data)+'\n').encode())
    dic={};words={}
    for l in r.splitlines():
        w,h,*xs=map(int,l.split());key=w,h
        assert len(xs)==len(set(xs)) and all(x.bit_count()==caps[w][h] for x in xs)
        dic[key]=Table(xs);words[key]=xs
    assert sorted(dic)==selected
    return dic,words
def refine(root,h,fixed,dd):
    # Every stored partition is saturated; all cells must select an optimal physical word.
    y=n=0;parts=[]
    for goal,delta,cs in fixed:
        assert not delta
        pp=[]
        for w,m,p,mp in cs:
            tab=dd[w,m];y|=scatter(tab.one,mp);n|=scatter(tab.zero,mp);pp.append((p,mp,tab))
        parts.append((goal,pp))
    squares=None
    while True:
        if y&n:return None
        prev=y,n
        y,n,ok=counts(y,n)
        if not ok:return None
        for goal,pp in parts:
            roles=[];work=[]
            for p,mp,tab in pp:
                one,zero=local(y,mp),local(n,mp);a=tab.allowed(one,zero)
                if not a:return None
                supports={tuple(v[j] for j in p):mask for v,mask in tab.sums.items() if mask&a}
                roles.append(tuple(sorted(supports)));work.append((mp,tab,one,zero,a,supports))
            keep=good_sums(tuple(roles),goal)
            if not keep:return None
            for (mp,table,one,zero,a,support),keepv in zip(work,keep):
                full=0
                for v in keepv:full|=support[v]
                z,w=table.forces(a&full,one,zero);y|=scatter(z,mp);n|=scatter(w,mp)
            if y&n:return None
        if squares is None:squares=primary.square_clauses(roots[root],h)
        for sw in squares:
            available=sw&~y
            if not available:return None
            if not(available&(available-1)):n|=available
        if prev==(y,n):return y,n
def output(root,record):
    start=cost();rows,w=setup(root);dd,words=tables(w)
    real=[];yes=collections.Counter()
    for h,n,gap in rows:
        if gap:result=0,0
        else:result=refine(root,h,ts(root,h,0),dd)
        if result is not None:
            y,no=result;real.append([hex(h),n,gap,hex(y),hex(no)]);yes[gap]+=1
    dat=dict(input_labels=sum(n for h,n,g in rows),input_orbits=len(rows),gap_hist=dict(collections.Counter(q for h,n,q in rows)),
             tables=len(dd),words=sum(map(len,words.values())),survivors=real)
    c=dict(cpu_s=round(cost()-start,4),peak_KiB=max(resource.getrusage(j).ru_maxrss for j in (resource.RUSAGE_SELF,resource.RUSAGE_CHILDREN)))
    f=D/f'reduce{root}.json.gz';z=json.loads(json.dumps(dat))
    if record:f.write_bytes(gzip.compress(json.dumps(dict(checked=z,cost=c),separators=(',',':')).encode(),mtime=0))
    else:assert json.loads(gzip.decompress(f.read_bytes()))['checked']==z
    print('surviving',dict(yes),sum(r[1] for r in real),c,flush=True)
if __name__=='__main__':output(17,'--record' in sys.argv)
