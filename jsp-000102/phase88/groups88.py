import json,gzip,itertools,functools,operator,sys
from pathlib import Path
P=Path(__file__).resolve().parent
def groups(k):
    a=[]
    for u,z in json.load(gzip.open(P.parent/'phase84/spectrum/exact.json.gz'))[str(k)]:
        w=sum((u[d]+(u[d+6]<<32))<<(64*d)for d in range(6))
        for t in z:a.append(w+(t<<384))
    assert len(a)==len(set(a))==(184 if k==4 else 281)
    todo=set(range(len(a)));rows=[]
    while todo:
        ids=[min(todo)];todo.remove(ids[0])
        for i in ids:
            js=sorted(j for j in todo if (a[i]^a[j]).bit_count()<=(2 if k==4 else 4))
            ids.extend(js);todo.difference_update(js)
        rows.append((functools.reduce(operator.and_,(a[i]for i in ids)),[(i,a[i])for i in sorted(ids)]))
    assert len(rows)==(79 if k==4 else 108)
    if k==4:
        z=json.loads((P/'q4/plans.json').read_bytes())
        assert sorted(tuple(i for i,v in row)for _,row in rows)==sorted(tuple(r['ids'])for r in z.values())
    return rows
def work():
    s='import Views87\nnamespace Roots88\nopen Masks86\nset_option maxRecDepth 24000\n'
    for k in [4,6]:
        s+='def row%d:List Group:=[\n'%k
        s+=',\n'.join('  (%d,[%s])'%(v,','.join('(%d,%d)'%m for m in row))for v,row in groups(k))+']\n'
    s+='end Roots88\n'
    f=P/'Roots88.lean'
    if '--record'in sys.argv:f.write_bytes(s.encode())
    else:assert f.read_bytes()==s.encode()
if __name__=='__main__':work()
