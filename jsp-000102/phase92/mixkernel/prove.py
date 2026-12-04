from extract import *
from collections import Counter
def project(cnf,core,lrat):
    actions=[];used=set();adds=set()
    for line in lrat.splitlines():
        t=line.split()
        if t[1]=='d':continue
        i,*row=map(int,t);n=row.index(0)
        assert row[-1]==0 and i>len(cnf) and i not in adds
        c,q=tuple(row[:n]),tuple(row[n+1:-1])
        for j in q:
            if j<=len(cnf):
                assert j>=1
                used.add(j)
            else:assert j in adds
        actions.append((i,c,q));adds.add(i)
    assert not actions[-1][1]
    base={i:tuple(cnf[i-1])for i in sorted(used)}
    hdr,*raw=core.splitlines()
    assert int(hdr.split()[-1])==len(raw)
    expect=Counter(tuple(sorted(map(int,s.split()[:-1]))) for s in raw)
    got=Counter(tuple(sorted(s))for s in base.values())
    assert got==expect,(len(got),len(expect))
    return base,actions

def proof(idx,base,actions):
    db=base.copy()
    cl=lambda c:''.join(f'v {abs(l)} = {str(l<0).lower()} → 'for l in c)+'False'
    out=['import Std','set_option maxRecDepth 100000','set_option maxHeartbeats 0',
         f'namespace MixKernel92.C{idx}',
         'theorem yes (b : Bool) (h : b = false → False) : b = true := by cases b <;> simp_all',
         'theorem no (b : Bool) (h : b = true → False) : b = false := by cases b <;> simp_all',
         'theorem impossible (v : Nat → Bool)']
    out+=['  (c'+str(i)+' : '+cl(c)+')' for i,c in base.items()]
    out+=['  : False :=']
    for i,c,hints in actions:
        db[i]=c
        env={t:f'h{j}'for j,t in enumerate(c)}
        out.append(f'  let c{i} : {cl(c)} :='+(' fun '+' '.join(f'h{j}'for j in range(len(c)))+' =>'if c else ''))
        for n,j in enumerate(hints):
            body=db[j]
            missing=set(body)-env.keys()
            assert len(missing)<=1
            call=' '.join([f'c{j}']+[env.get(u,'h')for u in body])
            if not missing:
                out.append('    '+call)
                break
            t=missing.pop()
            env[-t]=f'u{n}'
            op='yes' if t>0 else 'no'
            out.append(f'    let u{n} := {op} (v {abs(t)}) (fun h => {call})')
        else:raise AssertionError(i)
    out += [f'  c{i}', '#print axioms impossible',f'end MixKernel92.C{idx}']
    return '\n'.join(out)+'\n'
if __name__=='__main__':
 d=Path('/tmp/lratmix')
 for i,g in enumerate(groups()):
    c,_=model(g)
    b,a=project(c,(d/f'c{i}').read_text(),(d/f'p{i}').read_text())
    out=proof(i,b,a)
    print(i,len(b),len(a),len(out))
    if i==13:Path('Pilot.lean').write_text(out)
