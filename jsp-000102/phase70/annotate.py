"""Assign physical and prefix meanings to the four-hole DIMACS variables.

The assignments are proposals. Lean separately generates every legal rule
from the holes, the five required counts and the four sheets of the arms.
"""
from collections import Counter
import json
from pathlib import Path
import sys
from pysat.card import CardEnc, EncType

D=Path(__file__).resolve().parent
sys.path.insert(0,str(D/'four'))
from tail import model
from quotient import columns


def labels(row):
    nv,clauses=model(row)
    tags={i:(0,i) for i in range(1,321)}
    counters={}

    def add(i,meaning):
        assert i not in tags or tags[i]==meaning
        tags[i]=meaning

    def card(b,terms,cap):
        idx={x:i for i,x in enumerate(terms)}
        c=CardEnc.atmost(terms,cap,top_id=len(tags),encoding=EncType.seqcounter)
        for cl in c.clauses:
            if -cl[0] not in idx:
                typ,g,i,k=tags[-cl[0]]
                assert (typ,g,len(cl))==(2,b,2)
                add(cl[1],(2,b,i+1,k))
                rule=(3,b,i,k)
            else:
                i=idx[-cl[0]]
                if len(cl)==3:
                    typ,g,j,k=tags[-cl[1]]
                    assert (typ,g,j)==(2,b,i)
                    add(cl[2],(2,b,i+1,k+1))
                    rule=(4,b,i,k)
                elif cl[1]>0:
                    add(cl[1],(2,b,i+1,1))
                    rule=(2,b,i)
                else:
                    assert tags[-cl[1]]==(2,b,i,cap)
                    rule=(5,b,i)
            counters[tuple(cl)]=rule
        assert len(tags)==max(tags)==c.nv

    def ticks(b,terms,k):
        for _ in range(k):
            j=len(tags)+1
            add(j,(1,b,len(terms)))
            terms.append(j)

    card(0,list(range(161,193)),4)
    card(1,list(range(-161,-193,-1)),28)
    group=2+columns(row).index(18)
    terms=[]
    ticks(group,terms,32)
    card(group,terms,2)
    for j,h in enumerate(row[:2]):
        terms=[]
        for x in range(32):
            if h>>x&1:
                u=193+4*x+2*j
                terms.extend([-u,-(u+1),161+x])
            else:
                ticks(j+7,terms,2)
        card(j+7,terms,4)
    assert len(tags)==nv
    forbidden=0
    used=Counter()
    rules=[]
    for c in clauses:
        key=tuple(c)
        if key in counters:
            rules.append(counters.pop(key))
        elif max(map(abs,c))<=320:
            rules.append((0,forbidden))
            forbidden+=1
        else:
            v=c[-1]
            kind,b,i=tags[v]
            assert kind==1
            rules.append((1,b,i,used[v]))
            used[v]+=1
    assert not counters
    return [tags[i+1] for i in range(nv)],rules


def render(w):
    data=json.loads((D/'four/boards.json').read_bytes())['checked']
    wires=[]
    for j in data['reps']:
        names=[]
        for suf,rows in zip(['tags','rules'],labels(data['triples'][j])):
            name=f'arms{j}-{suf}.txt'
            (w/name).write_bytes(''.join(' '.join(map(str,r))+'\n' for r in rows).encode())
            names.append(f'(include_str "{name}")')
        wires.append(f'  ({j}, Charges70.wire '+ ' '.join(names)+')')
    src='import Arms70\nnamespace Arms70\ndef wires : List (Nat × Charges70.Wire) := [\n'
    (w/'Wire70.lean').write_bytes((src+',\n'.join(wires)+'\n]\nend Arms70\n').encode())


if __name__=='__main__':
    render(Path(sys.argv[1]))
