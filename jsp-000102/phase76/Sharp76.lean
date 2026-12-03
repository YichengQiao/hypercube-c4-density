import Zero76
import Incident76
import Large76
import One76

namespace Sharp76
open Core75 Fold75 Bound75 Repair75 Edge76 Problem76
open Problem76.Instance (disjoint)
set_option maxRecDepth 7000
set_option maxHeartbeats 2300000

theorem separate (p:Instance)(c:p.cut x i)(d:p.cut y j)(neq:slot x i≠slot y j):
    disjoint x i y j:=by
  have clash (a b:Nat)(cx:p.cut a i)(cy:p.cut b j)(n:slot a i≠slot b j):a≠b:=by
    intro h;subst b
    exact Incident76.impossible p cx cy (fun z=>n (by rw [z]))
  exact ⟨clash _ _ c d neq,clash _ _ c (p.reverse d) (by rwa [ends]),
    clash _ _ (p.reverse c) d (by rwa [ends]),
    clash _ _ (p.reverse c) (p.reverse d) (by rwa [ends,ends])⟩

theorem orient (p:Instance)(c:p.cut x i)(q:p.cross x i=1):
    ∃u,p.cut u i ∧ p.E u p.k=true ∧ slot u i=slot x i:=by
  cases v:p.E x p.k
  · have t:p.E (step x i) p.k=true:=by
      cases e:p.E (step x i) p.k
      · simp [Instance.cross,v,e]at q
      · rfl
    exact ⟨_,p.reverse c,t,ends _ _⟩
  · exact ⟨x,c,v,rfl⟩

theorem impossible (p:Instance):False:=by
  by_cases zero:p.a=0
  · exact Zero76.noPure p.g p.r p.sq p.large p.k p.keep p.odd p.two zero
  obtain ⟨x,i,y,j,c,d,n⟩:=p.twoCuts
  obtain ⟨_,l,r,_⟩:=p.separated c d (separate p c d n)
  obtain ⟨u,a,ut,ua⟩:=orient p c l.1.1
  obtain ⟨v,b,vt,vb⟩:=orient p d r.1.1
  have dis:=separate p a b (by rwa [ua,vb])
  by_cases one:p.a=1
  · exact p.oneImpossible a b dis ut one
  · exact Large76.impossible p a b dis ut vt (by omega)

/-- The crossing edges are unrestricted, but are unchanged during the repair.
    No square-freeness requirement is imposed on the repaired graph. -/
theorem threeDeletions (g r:Graph) (sq:free g) (big:683≤edgeCount g)
    (k:Axis) (keep:agrees g r k) (odd:oddShores r k):3≤delta r g:=by
  have t:=Deletion75.twoDeletions g r sq big k keep odd
  by_cases eq:delta r g=2
  · exact (impossible ⟨g,r,k,sq,big,keep,odd,eq⟩).elim
  · omega

def almost (g:Graph) (k:Axis):=∃r,agrees g r k ∧ oddShores r k ∧ delta r g≤2

theorem sharp (k:Axis) :
    (∀ g,free g → almost g k → edgeCount g≤682) ∧
     ∃ g,free g ∧ almost g k ∧ edgeCount g=682:=by
  constructor
  · rintro g sq ⟨r,keep,odd,few⟩
    by_cases h:683≤edgeCount g
    · have t:=threeDeletions g r sq h k keep odd
      omega
    · omega
  · obtain ⟨g,sq,⟨r,p,t,m⟩,e⟩:=(Repair75.sharp k).2
    exact ⟨g,sq,⟨r,p,t,by omega⟩,e⟩
#print axioms threeDeletions
#print axioms sharp
end Sharp76
