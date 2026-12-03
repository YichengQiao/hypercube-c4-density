"""Small optional exploration of the other three-full degree histogram."""
from search import solve,actions
def ordinary():
    for name,roots in [(444,(0,15,51)),(446,(0,15,113)),(448,(0,15,240)),(466,(0,15,243))]:
        group=actions(roots,None)
        if name==444:group=[(t,p) for t,p in group if p[3]^t==3 and p[213]==213]
        seen=set()
        for i in range(8):
            if i in seen:continue
            seen.update(p[1<<i].bit_length()-1 for t,p in group)
            solve(roots,None,0,f'ordinary-{name}-{i}.json',median=name==444,badcap=False,heavy=i,limit=2)
if __name__=='__main__':
    for med,bad in [(False,False),(False,True),(True,False)]:
        solve((0,15,51),None,1,f'cmp-{int(med)}-{int(bad)}.json',median=med,badcap=bad,common=170,limit=2)
    ordinary()
