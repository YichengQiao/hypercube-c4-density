"""Use every independent orientation of the forced central five-star with the same prices."""
from audit import *
def paired(row,marks):
    rhs,raw=cost_table(row)
    out=set()
    for center in range(256):
        if center.bit_count()!=5 or any(blocked(3,center,r,255) for r in ROOT):continue
        def choices(x,m):
            if x==3:return m==center
            a=(m==255 if x in ROOT else m.bit_count() in (5,6))
            return a and not any(blocked(x,m,r,255) for r in ROOT) and not blocked(x,m,3,center)
        options={x:[m for m in range(256) if choices(x,m)] for x in V}
        best={x:max(raw[x][m] for m in options[x]) for x in V}
        alternate={(x,D):max([raw[x][m] for m in options[x] if m&D!=D],default=-10**12)
               for x in V for D in range(256) if D.bit_count()==2}
        for x,m in marks:
            if blocked(x,m,3,center):out.add((x,m,center));continue
            val=sum(best.values())-best[x]+raw[x][m]
            for i,j in combinations([1<<k for k in range(8) if m>>k&1],2):
                D=i+j;v=x^D;val+=alternate[v,D]-best[v]
            if rhs>val:out.add((x,m,center))
    return out
def run2():
    marks=stages()
    centers=[c for c in range(256) if c.bit_count()==5 and not any(blocked(3,c,r,255) for r in ROOT)]
    assert len(centers)==8
    orbit={};represent=[]
    for a in [(x,m,c) for x,m in marks for c in centers]:
        if a in orbit:continue
        x,m,c=a;images={(p[x]^t,p[m],p[c]) for t,p in G};i=len(represent);represent.append((a,len(images)));orbit.update(dict.fromkeys(images,i))
    assert len(orbit)==735*8
    hit={orbit[x,m,c] for x,m in marks for c in centers if blocked(x,m,3,c)}
    results=[]
    for f in sorted(HERE.glob('dual-*.json'),key=lambda f:int(f.stem.split('-')[-1])):
        row=json.loads(f.read_bytes());touched={orbit[a] for a in paired(row,marks)}
        hit.update(touched);results.append([row['mark'],len(touched)])
    un=[(t,m) for t,m in marks if any(orbit[t,m,c] not in hit for c in centers)]
    remain=[(a,m) for i,(a,m) in enumerate(represent) if i not in hit]
    return dict(center_choices=centers,chart_orbits=len(represent),remaining=len(un),
                remaining_pairs=sum(m for a,m in remain),remaining_chart_orbits=remain,stages=results)
if __name__=='__main__':
    args=argparse.ArgumentParser();args.add_argument('--record',action='store_true');a=args.parse_args();s=time.process_time()
    v=json.loads(json.dumps(run2()));dt=round(time.process_time()-s,3);p=HERE/'paired.json'
    if a.record:p.write_text(json.dumps(dict(checked=v,cpu_s=dt),indent=1)+'\n')
    else:assert v==json.loads(p.read_bytes())['checked']
    print(v['remaining'],v['remaining_pairs'],len(v['remaining_chart_orbits']),dt)
