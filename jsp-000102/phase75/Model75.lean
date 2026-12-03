import Strict75
import Facet75
import Profile74

namespace Model75
open Full62 Physical66 Boundary69 Light71

def high (g : Graph) (h:Axis):=
  ∀ i j, h≠i → h≠j → i≠j → ∀ s, joins g i h s=51 →
    interior g h i s=248 → 39≤joins g i j s

theorem covers (facts:Profile74.Finite) (native:Facet75.top) (h:Axis) (pat:Axis→Bool) :
    (∃g,free g ∧ Paper70.ProfileA g h) ↔
    ∃g,free g ∧ Paper70.ProfileA g h ∧ Strict75.strong g pat ∧
       Profile74.localBound g h ∧ high g h:=by
  constructor
  · rintro ⟨g,sq,prof⟩
    obtain ⟨b,ok,nums,z⟩:=(Strict75.strongIff (direction g) pat).1 ⟨g,sq,fun _=>rfl⟩
    have A:Paper70.ProfileA b h:=⟨(nums h).trans prof.1,fun j hj=>(nums j).trans (prof.2 j hj)⟩
    refine ⟨b,ok,A,z,Profile74.excludes37 facts b ok h A,?_⟩
    exact fun i j a c d s e f=>Facet75.top39 facts.prev.prev.cube facts.prev.prev.high native
       b ok h i j ⟨a,c,d⟩ s A e f
  · rintro ⟨g,sq,prof,_⟩;exact ⟨g,sq,prof⟩
#print axioms covers
end Model75
