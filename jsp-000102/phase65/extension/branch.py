"""For a one-unit shortfall there is exactly one nonoptimal cell among the eight."""
from slack import *
def search(root,h,tab,yes,no,max_depth=3):
    ps=ts(root,h,3);nodes=[0,0]
    def test(y,n,forced,branched):
        nodes[0]+=1
        r=relax(root,h,y,n,tab,forced)
        if r is None:return True
        y,n=r
        if len(branched)>=max_depth:
            nodes[1]+=1;return False
        choice=None
        for k,(_,gap,cs) in enumerate(ps):
            if gap!=1 or k in branched:continue
            allgood=True
            for w,m,q,mp in cs:
                tt=tab[w,m]
                if not tt.allowed(local(y,mp),local(n,mp)):allgood=False;break
            if allgood:choice=k;break
        if choice is None:
            nodes[1]+=1;return False
        return all(test(y,n,forced|{(choice,j) for j in range(8) if j!=ex},branched|{choice}) for ex in range(8))
    return test(yes,no,set(),set()),nodes
def core(root,rs,dic):
    result=[]
    for j,r in rs:
        m,n,g,y,no=r
        result.append([j,search(root,int(m,16),dic,int(y,16),int(no,16))])
    return result
if __name__=='__main__':
    root=int(sys.argv[1]);rs=json.loads((D/f'slack{root}.json').read_bytes())['checked']['remaining']
    ks={(w,m,0) for j,hs,*_ in rs for _,g,cs in ts(root,int(hs,16),3) for w,m,p,mp in cs};dd,words=tables(ks)
    print(core(root,[(r[0],r[1:]) for r in rs],dd))
