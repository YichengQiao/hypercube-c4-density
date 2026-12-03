"""Labelled edge lists, independent matching and direct all-square checks."""
from collections import Counter
from itertools import combinations, permutations
from pathlib import Path
import hashlib

P = Path(__file__).resolve().parent

def read(name):
    lines = [tuple(map(int, line.split())) for line in (P/name).read_text().splitlines()]
    assert len(lines) == len(set(lines))
    return set(lines)

def write(name,g):
    (P/name).write_bytes(''.join(f'{x} {y}\n' for x,y in sorted(g)).encode())

def describe(g,n):
    assert all(0<=x<y<1<<n and (x^y).bit_count()==1 for x,y in g)
    histogram = [0]*5
    for i,j in combinations(range(n),2):
        a,b=1<<i,1<<j
        for x in range(1<<n):
            if not x&(a|b):
                q=((x,x+a),(x,x+b),(x+a,x+a+b),(x+b,x+a+b))
                histogram[sum(edge in g for edge in q)] += 1
    return dict(edges=len(g),directions=[sum(y-x==1<<i for x,y in g) for i in range(n)],squares=histogram)

def shores(g,d):
    def drop(x):return (x&((1<<d)-1))|((x>>(d+1))<<d)
    return [{(drop(x),drop(y)) for x,y in g if (x>>d&1)==(y>>d&1)==s} for s in range(2)]

def as_bank(g):
    v=[0]*7
    for x,y in g:v[(x^y).bit_length()-1]|=1<<((x if x.bit_count()%2==0 else y)&63)
    return v

def from_bank(v):
    out=set()
    for d,w in enumerate(v):
        for i in range(64):
            if w>>i&1:
                x=i|((i.bit_count()&1)<<6);out.add(tuple(sorted((x,x^(1<<d)))))
    return out

def flip(v,code,k,changed):
    v=set(v)
    while k:
        x=code&127;code>>=7;k-=1
        for d in range(7):v.symmetric_difference_update([tuple(sorted((x,x^(1<<d))))])
    assert code==0
    if changed!=448:
        d,i=divmod(changed,64);x=i|((i.bit_count()&1)<<6)
        v.symmetric_difference_update([tuple(sorted((x,x^(1<<d))))])
    return v

def glue(a,b):
    adj={x:[] for x in range(128) if x.bit_count()%2==0}
    for x,y in sorted(a&b):
        if y in adj:x,y=y,x
        adj[x].append(y)
    mate={}
    def augment(x,seen):
        for y in adj[x]:
            if y in seen: continue
            seen.add(y)
            if y not in mate or augment(mate[y],seen):mate[y]=x;return True
        return False
    for x in adj:augment(x,set())
    seen=set(adj)-set(mate.values()); reached=set(); work=list(seen)
    while work:
        for y in adj[work.pop()]:
            if y in reached: continue
            reached.add(y)
            if y in mate and mate[y] not in seen:seen.add(mate[y]);work.append(mate[y])
    cross=seen|{y for y in range(128) if y.bit_count()%2 and y not in reached}
    assert len(cross)+len(mate)==128 and all(x not in cross or y not in cross for x,y in a&b)
    whole=a|{(x+128,y+128) for x,y in b}|{(x,x+128) for x in cross}
    return whole,len(mate)

def relocate(g,p,tr):
    image=[tr^sum(((x>>i)&1)<<p[i] for i in range(7)) for x in range(128)]
    return {tuple(sorted((image[x],image[y]))) for x,y in g}

def digest(name):return hashlib.sha256((P/name).read_bytes()).hexdigest()
