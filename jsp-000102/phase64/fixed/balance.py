"""Optional exact four-axis direction-state propagation across the eight saturated cells."""
from tables import *
from itertools import combinations
def add_balance(f,ids_and_tables):
    order=[]
    def fresh():
        f.n+=1;return f.n
    for ids,pairs in ids_and_tables:
        groups={}
        for lo,hi in pairs:
            key=tuple((lo&s).bit_count()+(hi&s).bit_count() for s in BYSIDE)
            groups.setdefault(key,[]).append((lo,hi))
        choices={v:fresh() for v in sorted(groups)}
        f.rows.append(list(choices.values()))
        for a,b in combinations(choices.values(),2):f.rows.append([-a,-b])
        order.append(choices)
        # Each selected vector must be witnessed by one of its exact slot multiplicity words.
        for v,words in groups.items():
            lits=[]
            for lo,hi in words:
                w=fresh();lits.append(w)
                for k,i in enumerate(ids):
                    x=i+1;y=x+448
                    occ=(lo>>k&1)+(hi>>k&1)
                    if occ==0:f.rows.extend(([-w,-x],[-w,-y]))
                    if occ==1:f.rows.extend(([-w,x,y],[-w,-x,-y]))
                    if occ==2:f.rows.extend(([-w,x],[-w,y]))
            f.rows.append([-choices[v]]+lits)
    # Encode exact four moment sums by matching two four-cell sums.
    def plus(a,b):return tuple(x+y for x,y in zip(a,b))
    def complement(a):return tuple(85-x for x in a)
    halves=[order[:4],order[4:]]
    levels=[]
    for half in halves:
        layer=[{(0,0,0,0)}]
        for vec in half:layer.append({plus(s,v) for s in layer[-1] for v in vec})
        levels.append(layer)
    options=levels[0][-1]&{complement(v) for v in levels[1][-1]}
    shared={s:fresh() for s in sorted(options)}
    f.rows.append(list(shared.values()))
    # At most one midpoint. The two halves start at true and must both arrive.
    f.atmost(list(shared.values()),1)
    for h,half in enumerate(halves):
        following={s if not h else complement(s):q for s,q in shared.items()}
        for j in range(3,-1,-1):
            before={}
            for s in sorted(levels[h][j]):
                targets=[(q,following.get(plus(s,v))) for v,q in half[j].items()]
                if not any(u for _,u in targets):continue
                state=fresh();before[s]=state
                for q,u in targets:f.rows.append([-state,-q]+([u] if u else []))
            following=before
        if not following:f.rows.append([])
        else:f.rows.append([following[(0,0,0,0)]])
