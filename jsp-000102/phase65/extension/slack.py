from board import *
def relax(root,h,yes,no,dd,forced=()):
    parts=ts(root,h,3)
    squares=primary.square_clauses(roots[root],h)
    while True:
        old=yes,no
        if yes&no:return None
        yes,no,ok=counts(yes,no)
        if not ok:return None
        for l,(goal,gap,cs) in enumerate(parts):
            remaining=gap;accepted=[]
            for j,(w,m,p,mp) in enumerate(cs):
                tab=dd[w,m];y=local(yes,mp);n=local(no,mp);a=tab.allowed(y,n)
                if (l,j) in forced:
                    if not a:return None
                    force,ban=tab.forces(a,y,n);yes|=scatter(force,mp);no|=scatter(ban,mp)
                if a:accepted.append((mp,tab,a,y,n))
                else:remaining-=max(1,caps[w][m]-(40-n.bit_count()))
            if remaining<0:return None
            if remaining==0:
                for mp,tab,a,y,n in accepted:
                    force,ban=tab.forces(a,y,n);yes|=scatter(force,mp);no|=scatter(ban,mp)
        for sw in squares:
            x=sw&~yes
            if not x:return None
            if not x&(x-1):no|=x
        if (yes,no)==old:return yes,no
def allrows(root,record):
    t=cost();rs=data(root);keys={(w,m,0) for hs,*_ in rs for _,g,cs in ts(root,int(hs,16),3) for w,m,p,mp in cs}
    dd,words=tables(keys);res=[]
    for j,r in enumerate(rs):
        hs,n,g,y,nx=r;z=relax(root,int(hs,16),int(y,16),int(nx,16),dd)
        if z is not None:res.append([j,hs,n,g,hex(z[0]),hex(z[1])])
    print('remaining',len(res),collections.Counter(r[3] for r in res),[r[0] for r in res[:50]],cost()-t)
    f=D/f'slack{root}.json';checked=dict(remaining=res,input=len(rs),keys=len(keys))
    if record:f.write_text(json.dumps(dict(checked=checked,cost_s=cost()-t),separators=(',',':'))+'\n')
    else:assert checked==json.loads(f.read_bytes())['checked']
if __name__=='__main__':allrows(17,'--record' in sys.argv)
