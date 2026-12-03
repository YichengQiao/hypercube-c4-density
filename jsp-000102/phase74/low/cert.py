"""Bind residual matching lists to real Q8 edges, producing a Lean file."""
from retry import D,physical,solve,gzip,json,sys
def bits(record):
    _,row,pair,claim=record
    assert claim is not None
    mask=sum(1<<(8*v+7)for v in range(64)if not (row[0]>>v)&1)
    for s,t in enumerate([row,pair]):
        for b,j in enumerate([1,7]):
            for x,y in physical(t[j:j+6],bool(s)):
                mask |= 1<<(8*(64*s+128*b+min(x,y))+(x^y).bit_length()-1)
    vals=['['+','.join(f'({x},{y})' for x,y in g)+']' for g in claim[:3]]
    return '⟨'+','.join([hex(mask)]+vals+[str(claim[3])])+'⟩'
def render(names):
    src=(D.parents[1]/'phase72/exceptions/Exceptional72.lean').read_text(encoding='utf-8')
    src=src.split('-- Begin physical records')[0].replace('import Paper72','import Final73\nimport Paper72')
    src=src.replace('Exceptional72','Tickets74').replace('85 + 36 +','85 + 37 +')
    src=src.replace('packing (board g 7 6 false) 85','Packing73.packing (board g 7 6 false) 85 37')
    seeds=[]
    for n in names:
        rs=json.load(gzip.open(D/(n+'-tails.json.gz')))
        cs=json.load(gzip.open(D/(n+'.json.gz')))['checked']
        assert sum(k['stats'][-1]for k in cs['rows'].values())==len(rs)
        seeds.extend(bits(r)for r in rs)
    def unpack(n):return json.load(gzip.open(D.parent/'high130'/(n+'.json.gz')))
    hd=unpack('tickets');first=unpack('refine');last=unpack('members')
    assert set(last).isdisjoint(first)
    assert {str(i)for i,r in enumerate(hd)if r[-1]is None}==set(first)|set(last)
    for i,r in enumerate(hd):
        k=str(i)
        if k in first:r[-1]=first[k]
        if k in last:
            for t in last[k]:
                assert r[1][0]==t[1][0] and r[2]==t[2] and all(a&b==a for a,b in zip(r[1],t[1]))
                seeds.append(bits(t))
        else:seeds.append(bits(r))
    print('physical residual records',len(seeds))
    assert len(seeds)==335
    return src+'def cases : List Record := [\n'+',\n'.join(seeds)+''']
theorem checked : cases.all (fun t => decide (Good t)) = true := by native_decide

theorem excludes (r : Record) (mem : r∈cases) (g : Graph) (sq : free g)
    (prof : Paper70.ProfileA g 7) (hs : Boundary69.joins g 6 7 false=51)
    (inc : extendsSeed r g) : False := by
  have good := of_decide_eq_true (List.all_eq_true.mp checked r mem)
  have ok := (Columns73.actual g sq 7 6 (by decide) false prof hs).2
  exact ok 0 (.done (physicalPacking r g good inc))
theorem asLeaf (c : Constraints) (T : Nat)
    (ok : Packing73.packing c T 37) : Joint73.Refutation c T [] [] [] := by
  obtain ⟨p,q,u,a,b,d,m,x,y,z,lt⟩:=ok
  have eq : inter c.H m m m = both c.H m :=by
    funext v
    cases w:m v <;> simp [inter,both,w]
  exact .leaf p q u a b d m m m
    (fun i e t=>(x i t e).elim) (fun i e t=>(y i t e).elim)
    (fun i e t=>(z i t e).elim) (by rw [eq]; exact lt)

theorem refutes (r : Record) (mem : r∈cases) (g : Graph) (inc : extendsSeed r g) :
    Joint73.Refutation (board g 7 6 false) 85 [] [] [] := by
  exact asLeaf _ _ (physicalPacking r g (of_decide_eq_true (List.all_eq_true.mp checked r mem)) inc)
#print axioms refutes
#print axioms excludes
end Tickets74
'''
if __name__=='__main__':
    s=render(['both','lift'])
    target=D.parent/'Tickets74.lean'
    if '--record' in sys.argv: target.write_bytes(s.encode('utf8'))
    assert target.read_text(encoding='utf-8')==s
