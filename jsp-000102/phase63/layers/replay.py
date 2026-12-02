"""Independent physical replay. --full additionally regenerates the bounded search receipts."""
from itertools import combinations
from pathlib import Path
import hashlib,json,subprocess,sys,time
P=Path(__file__).resolve().parent
def child(name,*args):
    subprocess.run([sys.executable,'-B',str(P/name),*args],check=True)
def maximum_matching(graph):
    left=[x for x in range(128) if x.bit_count()%2==0];adj={x:[] for x in left}
    for x,y in graph:
        if x not in adj:x,y=y,x
        adj[x].append(y)
    mate={}
    def push(x,seen):
        for y in sorted(adj[x]):
            if y in seen:continue
            seen.add(y)
            if y not in mate or push(mate[y],seen):mate[y]=x;return True
        return False
    return sum(push(x,set()) for x in left)
def main():
    child('verify_six.py');child('sections.py');child('audit.py')
    facts=json.loads((P/'partners.json').read_bytes())['checked']['rows']
    for r in facts:
        a,b=r['shore_sizes'];inp=P/f'glued-{a}-{b}.edges'
        G={tuple(map(int,line.split())) for line in inp.read_bytes().splitlines()}
        shores=[{(x%128,y%128) for x,y in G if (x//128)==(y//128)==i} for i in (0,1)]
        assert [len(s) for s in shores]==r['shore_sizes']
        C={x for x,y in G if x^y==128}
        medium=shores[0]&shores[1]
        assert len(C)==128-maximum_matching(medium)==r['cross']
        assert not any(x in C and y in C for x,y in medium)
    if '--full' in sys.argv:
        child('partners.py');child('cuts.py');child('growth.py');child('balanced.py','--steep','--steps','270','--rounds','3')
    if '--prior' in sys.argv:
        child('chart2613.py');child('outside.py')
    print('physical certificates verified',flush=True)
if __name__=='__main__':main()
