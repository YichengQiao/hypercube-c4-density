"""Reconstruct each switch graph, its marked vertices, the separating cut bound and Lean sources."""
from collections import Counter
from hashlib import sha256
from itertools import combinations, product
from pathlib import Path
import argparse
import gzip
import json

HERE = Path(__file__).resolve().parent
BASE = HERE.parents[1] / "phase56"
LEDGER = BASE / "ledger/remaining.txt.gz"
IDS = (371,372,373,374,376,377,378,905,919,920,922,927,928,930,2058,2059,2060,2061,2062,2063,2064,2065,2066,3433,3436,3456,3457)
TYPES = (353,372,373)
GEOMETRY = [(8*x+i,8*x+j,8*(x^(1<<i))+j,8*(x^(1<<j))+i)
            for i in range(8) for j in range(i) for x in range(256) if not x&(1<<i|1<<j)]
EDGES = [8*x+i for i in range(8) for x in range(256) if not x & (1<<i)]
assert len(GEOMETRY)==1792 and len(EDGES)==1024
assert len(set(EDGES))==1024

def inspect(word):
    assert len(set(word))==len(word)==15 and set(word)<=set(EDGES)
    hits = [tuple(word.index(e) for e in f if e in word) for f in GEOMETRY]
    assert Counter(map(len,hits))=={0:1713,1:53,2:26}
    links = [t for t in hits if len(t)==2]
    assert len({tuple(sorted(t)) for t in links})==26
    marks = sorted({t[0] for t in hits if len(t)==1})
    adj = [set() for _ in word]
    for i,j in links:
        adj[i].add(j)
        adj[j].add(i)
    return links,marks,adj

def align(ref, new):
    a=ref[2]; b=new[2]
    domains={i: {j for j in range(15) if len(a[i])==len(b[j]) and
                 (i in ref[1])==(j in new[1])} for i in range(15)}
    def extend(m,ds):
        if not ds:return [m[i] for i in range(15)]
        i=min(ds,key=lambda z:len(ds[z]))
        for j in sorted(ds[i]):
            nxt={k:{v for v in vs if v!=j and ((v in b[j])==(k in a[i]))} for k,vs in ds.items() if k!=i}
            ans=extend({**m,i:j},nxt)
            if ans is not None:return ans
    return extend({},domains)

def component_data(model):
    links,marks,adj=model
    centers=sorted(set(range(15))-set(marks))
    assert len(centers)==2
    todo=set(marks); blocks=[]
    while todo:
        block={min(todo)}; prev=set()
        while prev!=block:
            prev=set(block)
            block.update(j for i in prev for j in adj[i] if j in marks)
        todo-=block
        blocks.append(sorted(block))
    return centers,blocks

def expr(terms):
    return " + ".join(terms) if terms else "0"
def neg(i):return f"(!x{i}).toNat"
def delta(i,j):return f"(xor x{i} x{j}).toNat"
def enc(items):return "["+",".join(map(str,items))+"]"

def template(n,model):
    links,marks,_=model
    centers,blocks=component_data(model)
    # Four assignments of the unmarked separator. Every marked vertex belongs to one component.
    body=[]
    cases=[]
    for a,b in product([False,True],repeat=2):
        clause=[]
        for k,group in enumerate(blocks):
            pairs=[(i,j) for i,j in links if i in group or j in group]
            e=[i for i in centers if any(i in p for p in pairs)]
            factors={centers[0]:a,centers[1]:b}
            score=-1000
            for bits in product([False,True],repeat=len(group)):
                z=dict(zip(group,bits))|factors
                val=sum(z[i]!=z[j] for i,j in pairs)-sum(not z[i] for i in group)
                score=max(score,val)
            name=f"local{n}_{k}_{int(a)}{int(b)}"
            def variable(i):return str(factors[i]).lower() if i in factors else f"x{i}"
            cut=expr([f"(xor {variable(i)} {variable(j)}).toNat" for i,j in pairs])
            deaths=expr([neg(i) for i in group])
            body.extend([f"private theorem {name} : ∀ {' '.join('x'+str(i) for i in group)} : Bool,",
                         f"    ({cut}) + {max(-score,0)} ≤ ({deaths}) + {max(score,0)} := by decide +kernel",""])
            clause += [f"    have h{k} := {name} "+' '.join('x'+str(i) for i in group)]
        clause+=["    simp only [Bool.toNat_true,Bool.toNat_false,Bool.not_true,Bool.not_false,Bool.false_xor,Bool.true_xor,Bool.xor_false,Bool.xor_true,Nat.add_zero,Nat.zero_add] at *",
                 "    omega"]
        cases.append("\n".join(clause))
    cut=expr([delta(i,j) for i,j in links])
    bound=f"({cut}) + 2*({expr([neg(i) for i in marks])}) ≤ 3*({expr([neg(i) for i in range(15)])})+10"
    body += [f"theorem t{n} : ∀ "+' '.join('x'+str(i) for i in range(15))+f" : Bool,\n    {bound} := by",
             "  intro "+' '.join('x'+str(i) for i in range(15)),
             f"  cases x{centers[0]} <;> cases x{centers[1]}"]
    for c in cases:body += ["  · "+c.lstrip()]
    return "\n".join(body)+"\n", [centers,blocks]

def row(n,word,model,chosen,perm):
    links,marks,_=model
    xs=enc([word[i] for i in marks])
    ordered=enc([i for i in EDGES if i in word])
    edges=enc([f"({word[i]},{word[j]})" for i,j in links])
    val=hex(sum(1<<e for e in word))
    call=" ".join(f"(g {word[i]})" for i in perm)
    terms=("total,cut,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero,Bool.xor_comm")
    # All predicates used in the graph theorem are the evaluated physical Q8 predicates.
    return f"""def w{n} : Graph := Nat.testBit {val}
def p{n} : List Nat := {xs}
private theorem d{n} : Geom w{n} p{n} ∧ links w{n}={edges} ∧
    supportOf w{n}={ordered} ∧ p{n}.all physicalEdges.contains=true := by unfold Geom; decide +kernel
private theorem price{n} (g : Graph) :
    total (links w{n}) (cut g) + 2*total p{n} (fun e => !(g e)) ≤
    3*total (supportOf w{n}) (fun e => !(g e))+10 := by
  have h := Cover57.t{chosen} {call}
  rw [d{n}.2.1,d{n}.2.2.1]
  simp only [p{n},{terms}] at *
  omega
theorem cover{n} (g : Graph) (hd : 683≤edgeCount g) (hc : SquareFree g) (hs : Syndrome w{n} g) :
    (p{n}.filter fun e => !(g e)).length ≤ 4 ∧ HitsEmpties g (p{n}.filter fun e => !(g e)) :=
  smallCover _ _ d{n}.1 price{n} g hd hc hs
theorem excludes{n} (h4 : NoSmallEmptyCover) (g : Graph) (hd : 683≤edgeCount g) (hc : SquareFree g) :
    ¬Syndrome w{n} g := exclusion _ _ d{n}.2.2.2 d{n}.1 price{n} h4 g hd hc
def priced{n} : Priced := ⟨{n},w{n},p{n},d{n}.2.2.2,cover{n}⟩
"""

def run(write):
    raw=gzip.decompress(LEDGER.read_bytes())
    assert sha256(raw).hexdigest()=="64245902dd5dba6ec401d49833d9fbfee626b59f5197e1ff3f0369a6105771ea"
    rows=[list(map(int,s.split())) for s in raw.splitlines()]
    parity=json.loads((BASE/'profile-audit/result.json').read_bytes())['checked']['compatible_A_row_indices']
    assert all(n in parity for n in IDS)
    models={k:inspect(rows[k]) for k in TYPES};sources={};cert={}
    head="namespace Cover57\nopen Row353\nset_option maxHeartbeats 5000000\nset_option maxRecDepth 100000\n"
    docs=[]
    for k in TYPES:
        t,blocks=template(k,models[k]);docs.append(t)
        cert[k]=dict(separator=blocks[0],components=blocks[1],members=[])
    sources["Templates.lean"]="import Generic\n"+head+"\n".join(docs)+"\nend Cover57\n"
    for n in IDS:
        m=inspect(rows[n]);matches=[(k,al) for k in TYPES if (al:=align(models[k],m)) is not None]
        assert len(matches)==1
        k,al=matches[0];cert[k]["members"].append(n)
        sources[f"Row{n}.lean"]="import Templates\n"+head+row(n,rows[n],m,k,al)+f"\n#print axioms cover{n}\n#print axioms excludes{n}\nend Cover57\n"
    sources['Collection.lean'] = '\n'.join('import Row'+str(n) for n in IDS)+'\n'+head + \
        'def certified : List Priced := ['+','.join('priced'+str(n) for n in IDS)+']\n' + \
        'theorem certified_ids : certified.map Priced.index='+enc(IDS)+' := rfl\n' + \
        'theorem excludes_listed (h4 : NoSmallEmptyCover) (g : Graph) (hd : 683≤edgeCount g) (hc : SquareFree g) :\n' + \
        '    ¬ (∃ t∈certified, ∃ m : Nat→Nat, PhysicalRelabel m ∧ Syndrome t.switches (pull m g)) := by\n' + \
        '  rintro ⟨t,_,m,hm,hs⟩\n  exact orbit_exclusion t h4 g hd hc hm hs\n' + \
        '#print axioms certified_ids\n#print axioms excludes_listed\nend Cover57\n'
    for f,data in sources.items():
        path=HERE/f
        if write:path.write_text(data,encoding="utf-8",newline="\n")
        assert path.read_text(encoding="utf-8")==data
    return cert

if __name__=="__main__":
    ap=argparse.ArgumentParser();ap.add_argument("--write",action="store_true")
    print(json.dumps(run(ap.parse_args().write),indent=1))

