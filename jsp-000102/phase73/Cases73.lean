import Small73
namespace Cases73
open Frame72 Full62 Light71 Boundary69 QuarterCuts69
set_option maxHeartbeats 2000000

def options : List (Nat × Nat × Nat × Nat) :=
 [(246,5,101,108),(246,6,102,107),(246,6,103,106),(246,6,104,105),
  (247,6,103,107),(247,6,104,106),(248,6,104,107)]

private theorem prices : ∀ k : Fin 7, k.val≠4 → 209≤cap k.val+cap (13-k.val) →
   k.val=5 ∨ k.val=6 := by decide +kernel

theorem seven (cube : Quarter69.UpperInputs) (ext : Columns73.Inputs)
    (small : Small73.packingInput) (g : Graph) (sq : free g)
    (h i j : Axis) (ne : h≠i ∧ h≠j ∧ i≠j)
    (s : Bool) (prof : Paper70.ProfileA g h) (hs : joins g i h s=51)
    (hj : joins g i j s≤37) :
    joins g i j s=37 ∧ ∃ t : Bool, (interior g h i s, holes g h i j s t,
       horizontal g h i j s t,horizontal g h i j s (!t)) ∈ options := by
  have j37:=Columns73.lower37 cube ext g sq h i j ne s prof hs
  refine ⟨by omega,?_⟩
  have r (t : Bool) : holes g h i j s t+holes g h i j s (!t)=13 := by
    have f:=sideTotal g h i ne.1 s
    have u:=(row g h i j s t).trans (marginalEq g h i s)
    omega
  obtain ⟨t,ht⟩ : ∃ t, holes g h i j s t<7 := by
    have u:=r true
    change holes g h i j s true+holes g h i j s false=13 at u
    by_cases e : holes g h i j s true<7
    · exact ⟨true,e⟩
    · exact ⟨false,by omega⟩
  have x:=Lift69.bound cube g sq h i j ne s t
  have y:=Lift69.bound cube g sq h i j ne s (!t)
  have eq:=r t
  have n:=ShoreLower69.floor cube g sq h i j s t ne prof.2
  rw [←interior_eq_shore g h i j s t ne] at n
  have e:=interior_eq_shore g h i j s t ne
  unfold Boundary69.shore at e
  have v:=prices ⟨holes g h i j s t,ht⟩
  dsimp only at v
  rw [show 13-holes g h i j s t=holes g h i j s (!t) by omega] at v
  have no : holes g h i j s t≠4:=by
    intro bad
    have :=Small73.fourForces38 cube small g sq h i j ne s t prof hs bad
    omega
  refine ⟨t,?_⟩
  simp only [options,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq]
  rcases v no (by omega) with k|k
  · rw [k,show cap 5=101 from rfl] at x
    rw [show holes g h i j s (!t)=8 by omega,show cap 8=108 from rfl] at y
    left
    omega
  · rw [k,show cap 6=104 from rfl] at x
    rw [show holes g h i j s (!t)=7 by omega,show cap 7=107 from rfl] at y
    have vals : horizontal g h i j s t=102 ∨ horizontal g h i j s t=103 ∨
        horizontal g h i j s t=104 := by omega
    rcases vals with m|m|m <;> simp [m,k] <;> omega

#print axioms seven
end Cases73
