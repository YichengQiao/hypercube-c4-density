import Three74
namespace Facet75
open Frame72 Full62 Light71 Boundary69
set_option maxHeartbeats 1200000

def top :=
  ∀ g h i s, Columns73.data g h i s → interior g h i s=248 →
    Columns73.lowest g h i s 38 → Joint73.Refutation (board g h i s) 85 [] [] []

theorem top39 (cube : Quarter69.UpperInputs) (prev : Terminal73.top) (native : top)
    (g : Graph) (ok : free g) (h i j : Axis) (ne:h≠i ∧ h≠j ∧ i≠j)
    (s : Bool) (A : Paper70.ProfileA g h) (heavy : joins g i h s=51)
    (p : interior g h i s=248): 39≤joins g i j s:=by
  have lower (l:Axis) (a:h≠l) (b:i≠l):38≤joins g i l s:=
    Terminal73.top38 cube prev g ok h i l ⟨ne.1,a,b⟩ s A heavy p
  have hi:=lower j ne.2.1 ne.2.2
  by_cases hit:joins g i j s=38
  · have d:=(Columns73.actual g ok h i ne.1 s A heavy).1
    have e:=native g h i s d p ⟨lower,j,ne.2.1,ne.2.2,hit⟩
    exact (Joint73.physical g ok h i ne.1 s A heavy e).elim
  · omega
#print axioms top39
end Facet75
