"""Third deletion test, conditional on the reduction in FOUR.md."""
import itertools as it
import hashlib, json, time
from pathlib import Path
D=[1,2,4,8,16,32,64]
def edge(x,i):
    return (min(x,x^i),max(x,x^i))
def boards(n,c,d,twin):
    # Twin means the third removal is TT. Otherwise it is TU (x over T).
    pay={(0,2),(4,5),[(0,8),(8,9)][c],[edge(4,n),edge(n+4,2)][d]}
    on=pay | {(1,3),(2,3),(0,4),(1,5),(2,6),(5,7),(6,7),
              (0,8),(1,9),(8,9),edge(4,n),edge(6,n),edge(4+n,2)}
    off={(0,1),(4,6),(3,7)}
    if n==8:off.add((8,12))
    T={v for e in pay for v in e}
    basic=0; terminal=[]
    for x,i in it.product(range(128),D):
        y=x^i
        r=edge(x,i); R=set(r)
        if r in on or R&{1,6}: continue
        if twin:
            if x>y:continue
        elif R&{0,4} or y in T:continue
        cand=[]
        for j in D:
            if j==i:continue
            path={edge(x,j),edge(y,j),edge(x^j,i)}
            if not path&off and path&pay:cand.append(path)
        if len(cand)<2:continue
        basic+=1
        if twin:
            if not c and 0 not in R:continue
            if not d and 4 not in R:continue
            t=T|R
            forbid={edge(z,j) for z,sel in [(0,{2,4,8}),(4,{1,4,n})]
                    for j in D if z^j in t and j not in sel}
            good=sum(not (path&forbid) for path in cand)
            need=2+len(R&{2,5,8,4+n})+int(bool(R&{0,4}))
            if good>=need:terminal.append([x,y])
        else:
            for a,b in it.combinations(cand,2):
                mandatory=on|a|b
                # If either end is a selected neighbor of a normal tip, its
                # other end (distance two from that tip) cannot spoil the field.
                if any((z^u) in D and edge(z,z^u) in mandatory
                       for z in (0,4) for u in R):continue
                terminal.append([x,y])
    return [n,c,d,twin,basic,terminal]

def main():
    start=time.process_time()
    cases=[boards(*args) for args in it.product([8,16],range(2),range(2),(True,False))]
    assert all(not row[-1] for row in cases), cases
    result={'script_sha256':hashlib.sha256(Path(__file__).read_bytes().replace(b'\r\n',b'\n')).hexdigest(),
            'cases':cases,'cpu_s':time.process_time()-start}
    prior=Path(__file__).with_name('third.json')
    if prior.exists():
        prev=json.loads(prior.read_text())
        assert all(prev[k]==v for k,v in result.items() if k!='cpu_s')
    print(json.dumps(result))
if __name__=='__main__':main()

