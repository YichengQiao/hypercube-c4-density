"""Label the actual signed DIMACS variables and each original clause with its physical rule."""
from pysat.card import CardEnc,EncType
from solve import E

def labels(h,goals,n,cs):
    tags={1+i:(0,i,0) for i in range(192)}
    tags.update({193+i:(1,i,0) for i in range(192)})
    ls=[[] for _ in range(6)];top=384;rules=[]
    for i,(x,y) in enumerate(E):
        if ((h>>x)|(h>>y))&1:ls[i//32].extend((-(i+1),-(193+i)))
        else:
            top+=1;tags[top]=(2,i,0);ls[i//32].append(top)
            rules.extend([(j,0,i,0) for j in range(4)])
    for i in range(240):rules.extend([(4,0,i,0),(5,0,i,0)])
    def add(i,t):
        assert i>0 and (i not in tags or tags[i]==t)
        tags[i]=t
    for d in range(6):
        xs=ls[d];index={x:i for i,x in enumerate(xs)}
        lim=len(xs)-goals[d]
        c=CardEnc.atmost(xs,lim,top_id=top,encoding=EncType.seqcounter);top=max(top,c.nv)
        assert c.clauses==cs[len(rules):len(rules)+len(c.clauses)]
        for row in c.clauses:
            if -row[0] in index:
                i=index[-row[0]]
                if len(row)==1:
                    assert lim==0;rules.append((10,d,i,0))
                elif len(row)==3:
                    t,j,k=tags[-row[1]];assert (t,j)==(3+d,i)
                    add(row[2],(3+d,i+1,k+1));rules.append((8,d,i,k))
                elif row[1]>0:
                    add(row[1],(3+d,i+1,1));rules.append((6,d,i,0))
                else:
                    assert tags[-row[1]]==(3+d,i,lim);rules.append((9,d,i,0))
            else:
                t,i,k=tags[-row[0]];assert t==3+d and len(row)==2
                add(row[1],(3+d,i+1,k));rules.append((7,d,i,k))
    assert len(rules)==len(cs) and set(tags)==set(range(1,n+1))
    out=lambda rows:(''.join(' '.join(map(str,r))+'\n' for r in rows)).encode()
    return out(tags[i] for i in range(1,n+1)),out(rules)

def final_text(lst,groups,n):
    return ('open Physical\ndef cases : List Wired := '+lst+
    '\ntheorem checkedAll : cases.all certified = true := by simp [cases,List.all_append,'+
    ','.join(x+'.validated' for x in groups)+']\n'+
    'theorem caseIds : cases.map (fun p=>p.board.id) = List.range '+str(n)+' := by native_decide\n'+
    'theorem allFullUnsat (p : Wired) (hp : p ∈ cases) (v : Nat→Bool) : ¬ Sat v p.board.full :=\n'+
    '  fullUnsat p.board (Bool.and_eq_true_iff.mp (List.all_eq_true.mp checkedAll p hp)).1 v\n'+
    'theorem noPhysicalBoard (p : Wired) (hp : p ∈ cases) (a b : Nat→Bool)\n'+
    '    (free : squareFree p.board.holes a b) : ¬goalsMet p.board.goals a b :=\n'+
    '  physicalUnsat p (List.all_eq_true.mp checkedAll p hp) a b free\n'+
    '#print axioms allFullUnsat\n#print axioms noPhysicalBoard\n')
