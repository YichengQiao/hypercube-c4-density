"""All minimum vertex covers at the one-square boundary of 85 connectors."""
def matching(edges):
    adj={v:[] for v in range(128) if v.bit_count()%2==0}
    for a,b in sorted(edges):
        if a not in adj:a,b=b,a
        adj[a].append(b)
    right={}
    def visit(v,seen):
        for w in adj[v]:
            if w in seen:continue
            seen.add(w)
            if w not in right or visit(right[w],seen):right[w]=v;return True
        return False
    for v in adj:visit(v,set())
    return sorted((a,b) for b,a in right.items())

def covers(edges,m):
    # A cover of size |m| selects exactly one end per matching edge and no other vertex.
    var={};labels=[]
    for i,(a,b) in enumerate(m):
        var[a]=2*i;var[b]=2*i+1;labels.extend((a,b))
    force=[];implies=[[] for _ in labels]
    for a,b in edges:
        u,v=var.get(a),var.get(b)
        if u is None and v is None:return
        if u is None:force.append(v);continue
        if v is None:force.append(u);continue
        implies[u^1].append(v);implies[v^1].append(u)
    def trace(s,queue):
        while queue:
            a=queue.pop()
            if s>>a&1:continue
            if s>>(a^1)&1:return None
            s|=1<<a;queue.extend(implies[a])
        return s
    def enum(s):
        if s is None:return
        j=next((i for i in range(0,len(labels),2) if not(s>>i&3)),None)
        if j is not None:
            for k in (j,j^1):yield from enum(trace(s,[k]))
            return
        cover={v for i,v in enumerate(labels) if s>>i&1}
        assert len(cover)==len(m) and all(x in cover or y in cover for x,y in edges)
        yield cover
    yield from enum(trace(0,force))

def variants(a,b):
    common=a&b;m=matching(common)
    assert len(m)==44
    for x,y in m:
        e=(min(x,y),max(x,y));remain=common-{e};mm=matching(remain)
        if len(mm)!=43:continue
        for c in covers(remain,mm):
            assert x not in c and y not in c
            yield e,set(range(128))-c
