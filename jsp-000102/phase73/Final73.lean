import Terminal73
import Odd58
namespace Final73
open Full62 Light71 Boundary69 QuarterCuts69
set_option maxHeartbeats 900000

def options : List (Nat × Nat × Nat) :=
 [(246,102,107),(246,103,106),(246,104,105),(247,103,107),(247,104,106)]

private theorem extract (p k a b : Nat) (e : (p,k,a,b) ∈ Terminal73.options)
    (f : k≠5) : k=6 ∧ (p,a,b) ∈ options := by
  simp only [Terminal73.options,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at e
  rcases e with h|h|h|h|h|h
  · exact (f h.2.1).elim
  all_goals obtain ⟨rfl,rfl,rfl,rfl⟩ := h; decide +kernel

/-- Exactly five necessary numerical alternatives at the 37-edge endpoint.
    The parameter types specify the entire native coverage still needed. -/
theorem five (cube : Quarter69.UpperInputs) (ext : Columns73.Inputs)
    (small : Small73.packingInput) (mixed : Mixed73.packingInput)
    (odd : Odd58.packingInput) (last : Terminal73.top)
    (g : Graph) (sq : free g) (h i j : Axis) (ne : h≠i ∧ h≠j ∧ i≠j)
    (s : Bool) (prof : Paper70.ProfileA g h) (hs : joins g i h s=51)
    (hj : joins g i j s≤37) :
    joins g i j s=37 ∧ ∃ t : Bool, holes g h i j s t=6 ∧ holes g h i j s (!t)=7 ∧
       (interior g h i s, horizontal g h i j s t,horizontal g h i j s (!t)) ∈ options := by
  obtain ⟨v,t,e,_⟩:=Terminal73.six cube ext small mixed last g sq h i j ne s prof hs hj
  have no : holes g h i j s t≠5 := by
    intro bad
    have :=Odd58.fiveForces38 cube mixed odd g sq h i j ne s t prof hs bad
    omega
  obtain ⟨k,mem⟩:=extract _ _ _ _ e no
  have r:=(row g h i j s t).trans (marginalEq g h i s)
  have q:=sideTotal g h i ne.1 s
  exact ⟨v,t,k,by omega,mem⟩
#print axioms five
end Final73
