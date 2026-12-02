"""Produce the phase-57 physical canonical chart from phase-56's proof template and the actual row."""
from hashlib import sha256
from pathlib import Path
import argparse,gzip,sys
from extract import H
J=H.parents[1]
def build():
    sys.path.insert(0,str(H.parent))
    from canonical_key import key
    w=list(map(int,gzip.decompress((J/'phase56/ledger/remaining.txt.gz').read_bytes()).splitlines()[401].split()))
    sig,(origin,order)=key([(e//8,e//8^(1<<(e%8))) for e in w])
    assert len(sig)==53 and len(w)==15
    def mv(v):return sum((((v^origin)>>d)&1)<<i for i,d in enumerate(order))
    packed=sum(mv(v)<<(8*v) for v in range(256))
    a=(J/'phase56/ledger/Orbit.lean').read_text(encoding='utf-8')
    a=a.replace('import Bridge\nnamespace Row353\nnamespace Orbit','import Bridge\nimport Excludes401\nnamespace Physical57.Row401.Atlas\nopen Row353')
    pos=a.index('/--')
    end=a.index('theorem mv_formula')
    a=a[:pos]+f"""-- A vertex is first XORed with {origin}. Its new bits read old positions {order}.
def permAxis (i : Nat) := {list(map(order.index,range(8)))}[i]?.getD 8
def mvFormula (v : Nat) := let a := v ^^^ {origin}
  """+'+'.join(f'(((a >>> {d}) &&& 1)*{1<<i})' for i,d in enumerate(order))+f"""
def mv (v : Nat) := ({hex(packed)} >>> (8*v)) &&& 255
"""+a[end:]
    start=a.index('def canonicalWords');end=a.index('def faceWord')
    a=a[:start]+"def canonicalWords := ["+','.join(map(str,sig))+"]\n"+a[end:]
    a=a.replace('odd switched f == canonicalWords','odd Physical57.Row401.t f == canonicalWords')
    a=a.replace(' : hasSyndrome (pull edgeImage g) := by',' : ∀f∈faces, (!(odd (pull edgeImage g) f))=odd Physical57.Row401.t f := by')
    a=a[:a.index('#print axioms checkedRelabel')]+'''end Physical57.Row401.Atlas

namespace Physical57.Row401
private theorem sameFull (g : Row353.Graph) (f : Row353.Face) :
    Row353.full g f=false ↔ Wedge56.full g f=0 := by
  rcases f with ⟨a,b,c,d⟩
  cases ha:g a <;> cases hb:g b <;> cases hc:g c <;> cases hd:g d <;>
    simp [Row353.full,Row353.sides,Wedge56.full,ha,hb,hc,hd]

private theorem transferFull (m : Nat→Nat) (hm : Row353.PhysicalRelabel m)
    (g : Wedge56.Graph) (hc : ∀f∈Wedge56.faces,Wedge56.full g f=0) :
    ∀f∈Wedge56.faces,Wedge56.full (Row353.pull m g) f=0 := by
  have h : Row353.SquareFree g := fun f hf => (sameFull g f).mpr (hc f hf)
  exact fun f hf => (sameFull _ f).mp (Row353.relabel_clean g m hm h f hf)

/-- Exclusion in the explicitly normalized 53-square physical chart. -/
theorem canonical_excludes (g : Wedge56.Graph) (he : Wedge56.countEdges g=683)
    (hf : ∀f∈Wedge56.faces,Wedge56.full g f=0) : ¬Atlas.canonicalSyndrome g := by
  intro hc
  have hd : Wedge56.countEdges (Row353.pull Atlas.edgeImage g)=683 :=
    (Row353.relabel_count g Atlas.edgeImage Atlas.checkedRelabel).trans he
  apply excludes _ hd (transferFull _ Atlas.checkedRelabel _ hf)
  intro f hmem
  have a:=Atlas.canonicalPull g hc f hmem
  rcases f with ⟨u,v,y,z⟩
  change Row353.odd (Row353.pull Atlas.edgeImage g) (u,v,y,z) = !(Row353.odd t (u,v,y,z))
  cases h: Row353.odd t (u,v,y,z) <;> simp_all

/-- The same exclusion on the full physical orbit. -/
theorem canonical_orbit_excludes (g : Wedge56.Graph) (he : Wedge56.countEdges g=683)
    (hf : ∀f∈Wedge56.faces,Wedge56.full g f=0) {m : Nat→Nat} (hm : Row353.PhysicalRelabel m) :
    ¬Atlas.canonicalSyndrome (Row353.pull m g) :=
  canonical_excludes _ ((Row353.relabel_count g m hm).trans he) (transferFull _ hm _ hf)

#print axioms Atlas.checkedRelabel
#print axioms Atlas.canonicalPull
#print axioms canonical_excludes
#print axioms canonical_orbit_excludes
end Physical57.Row401
'''
    return w,sig,(origin,order),a
if __name__=='__main__':
    ap=argparse.ArgumentParser();ap.add_argument('--write',action='store_true');args=ap.parse_args()
    w,s,perm,a=build();p=H.parent/'physical/Chart401.lean'
    if args.write:p.write_text(a,encoding='utf-8',newline='\n')
    assert p.read_text(encoding='utf-8')==a
    print(w,perm,len(s),sha256(a.encode()).hexdigest())

