"""Lower bound the loss needed on any already placed subset of a dense word."""
import itertools,subprocess as sp
def cost(v):
    faces={}
    for e in v:
        for i in range(7):
            if i!=e%8:
                m=(1<<i)|(1<<(e%8))
                s=(e//8&~m,m)
                faces[s]=faces.get(s,0)+1
    return sum(n//2 for n in faces.values())
def table(t):
    ans=[]
    for n,c in [(5,7),(6,8),(6,9)]:
        p=sp.check_output([t/'upper',str(n),str(c)],stderr=sp.DEVNULL)
        words=[list(map(int,s.split()))for s in p.splitlines()]
        assert all(cost(w)==c for w in words)
        limits=[min(cost(u)for v in words for u in itertools.combinations(v,l)) for l in range(n+1)]
        print(n,c,len(words),limits);ans.append((n,c,limits))
    return ans
if __name__=='__main__':
    import sys,pathlib
    table(pathlib.Path(sys.argv[1]))
