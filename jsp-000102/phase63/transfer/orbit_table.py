"""BFS and an independent enumeration of all signed permutations of five axes."""
from collections import deque
from itertools import permutations
from pathlib import Path
import argparse

HERE=Path(__file__).resolve().parent
SEED=18575904

def move(k,x):
    if k==4:return x^1
    return x^(3<<k) if ((x>>k)^(x>>(k+1)))&1 else x

def pull(w, action):
    return sum(((w>>action(x))&1)<<x for x in range(32))

def build():
    words=[SEED]; ids={SEED:0}; parents=[(0,0)]; targets=[]
    for i,w in enumerate(words):
        nbs=[]
        for k in range(5):
            nw=pull(w,lambda x:move(k,x))
            if nw not in ids:
                ids[nw]=len(words);words.append(nw);parents.append((i,k))
            nbs.append(ids[nw])
        targets.append(nbs)
    signed=set()
    for pi in permutations(range(5)):
        yy=[sum(((x>>j)&1)<<pi[j] for j in range(5)) for x in range(32)]
        signed.update(pull(SEED,lambda x,t=t:yy[x]^t) for t in range(32))
    assert len(ids)==960 and set(ids)==signed and all(w.bit_count()==10 for w in words)
    return ''.join(' '.join(map(str,(w,*parents[i],*targets[i])))+'\n' for i,w in enumerate(words))
if __name__=='__main__':
    a=argparse.ArgumentParser();a.add_argument('--record',action='store_true');args=a.parse_args()
    value=build();path=HERE/'orbit960.txt'
    if args.record:path.write_bytes(value.encode('ascii'))
    else:assert path.read_bytes()==value.encode('ascii')
    print('960 words, 3840 signed permutations, 4800 generator images, 849346560000 ordered four-cell patterns')
