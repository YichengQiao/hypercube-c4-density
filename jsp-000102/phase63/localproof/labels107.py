"""Recover and label the exact clause schemas of the published sequential counter."""
from pathlib import Path


def labels(cnf,edges,holes,n):
    tags={i+1:(0,i,0) for i in range(80)}
    tags.update({i+81:(1,i,0) for i in range(80)})
    rules=[];face_index=0
    losses=[]; idx=160
    for e,(x,y) in enumerate(edges):
        if (holes>>x | holes>>y)&1:
            losses.extend([-(e+1),-(81+e)])
        else:
            idx+=1;tags[idx]=(2,e,0);losses.append(idx)
            for ty in (0,1,2,3):rules.append((ty,e,0))
    for i in range(80):
        rules.extend(((4,i,0),(5,i,0)))
    loss_pos={v:i for i,v in enumerate(losses)}
    needs=lambda atom: atom[0]==3
    def add(v,tag):
        assert v>0 and (v not in tags or tags[v]==tag);tags[v]=tag
    for c in cnf[len(rules):]:
        if -c[0] in loss_pos:
            i=loss_pos[-c[0]]
            if len(c)==3:
                t,j,k=tags[-c[1]];assert t==3 and j==i
                add(c[2],(3,i+1,k+1));rules.append((8,i,k))
            elif c[1]>0:
                add(c[1],(3,i+1,1));rules.append((6,i,0))
            else:
                assert tags[-c[1]]==(3,i,15);rules.append((9,i,0))
        else:
            t,i,k=tags[-c[0]];assert t==3 and len(c)==2 and c[1]>0
            add(c[1],(3,i+1,k));rules.append((7,i,k))
    assert len(rules)==len(cnf) and set(tags)==set(range(1,n+1))
    form=lambda rows:("".join(" ".join(map(str,r))+"\n" for r in rows)).encode()
    return {"vars.txt":form([tags[i] for i in range(1,n+1)]),"rules.txt":form(rules)}

