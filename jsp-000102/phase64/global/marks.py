from search import *
def marked():
    roots=(0,15,51);grp=actions(roots,None)
    faces=lambda x,m:{(p[0],x&p[0]) for p in [(q,) for q in range(256) if q.bit_count()==2 and q&m==q]}
    odd={(q,x) for q in range(256) if q.bit_count()==2 for x in range(256) if not x&~q and sum(r&q==x for r in roots)%2}
    seen=set();ans=[]
    for x in range(256):
      if x.bit_count()%2 or x in roots:continue
      for m in range(256):
        if m.bit_count()!=4 or (x,m) in seen:continue
        if any((x^r).bit_count()==2 and (x^r)&m==(x^r) for r in roots):continue
        j=len(faces(x,m)&odd)
        if j<5:continue
        orb={(p[x]^t,p[m]) for t,p in grp};seen.update(orb);ans.append((x,m,j,len(orb)))
    return ans
if __name__=='__main__':
    rows=marked();print(len(rows),rows,flush=True)
    from sys import argv
    for n in map(int,argv[1:]):
        x,m,*_=rows[n];solve((0,15,51),(x,m),1,'dual-%d.json'%n)
