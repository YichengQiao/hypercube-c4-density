"""Extract and renumber only the clauses transitively used by the empty LRAT inference."""
def compact(raw,trace):
    lines=raw.splitlines()
    assert lines[0].startswith(b"p cnf ")
    original=[list(map(int,line.split())) for line in lines[1:]]
    assert all(row and row[-1]==0 and 0 not in row[:-1] for row in original)
    clauses=[row[:-1] for row in original]
    steps=[]
    for line in trace.splitlines():
        ts=line.split()
        if ts[1]==b"d":continue
        ts=list(map(int,ts));k=ts.index(0)
        assert ts[-1]==0 and all(h>0 for h in ts[k+1:-1])
        steps.append((ts[0],ts[1:k],ts[k+1:-1]))
    assert steps and not steps[-1][1]
    live={steps[-1][0]}
    for k,_,hs in reversed(steps):
        if k in live:live.update(hs)
    original_ids=sorted(i for i in live if i<=len(clauses))
    positions={k:i for i,k in enumerate(original_ids,1)}
    out=[]
    for k,c,hs in steps:
        if k in live:
            assert k not in positions and all(v in positions for v in hs)
            positions[k]=len(positions)+1
            out.append([positions[k],*c,0,*[positions[h] for h in hs],0])
    def emit(rows):return ("".join(" ".join(map(str,row))+"\n" for row in rows)).encode()
    return {"dense.lrat":emit(out),"core.ids":emit([i] for i in original_ids),
            "core.txt":emit(clauses[i-1] for i in original_ids),"full.txt":emit(clauses)}

