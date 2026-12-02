import Lift62

namespace Leaf62
open Full62

/-- Indicator of a physical vertex of degree one. -/
def leaf (g : Graph) (x : Nat) := (decide (deg g x = 1)).toNat
def leafCount (g : Graph) (b : Bool) := total (shore b) (leaf g)

private theorem rootCost (g : Graph) (x : Nat) :
    345*h g x + 66*deficit g x + 270*leaf g x ≤ cost (deg g x) := by
  cases hf : complete g x with
  | true => simp [h,hf,leaf,deficit,fullDeg g x hf,cost]
  | false =>
    have cap:=totalLe axes (fun i=>(on g x i).toNat) (fun _=>1) (fun _ _=>Bool.toNat_le _)
    rw [const,axesLen] at cap
    change deg g x≤8 at cap
    let j : Fin 9 := ⟨deg g x,by omega⟩
    have cases9 (v : Fin 9) : 66*(5-v.val)+270*(decide (v.val=1)).toNat ≤ cost v.val := by
      decide +revert +kernel
    simpa [h,hf,leaf,deficit,j] using cases9 j

theorem side (g : Graph) (sq : free g) (b : Bool) (fund : budget g b) :
    345*fullCount g b + 264*fullCount g (!b) + 198*fullPairs g (!b)
      + 270*leafCount g b ≤ 1149 := by
  have incidence:=disjointCharge g sq (!b)
  simp only [Bool.not_not] at incidence
  have account:=totalLe (shore b) _ _ (fun x _=>rootCost g x)
  rw [add,add,scale,scale,scale] at account
  unfold budget at fund
  unfold leafCount fullCount at *
  omega

/-- With three full vertices, the two disjoint shores together contain at most one leaf.
The only six-cube premises are the same physical inequalities as in Lift62.atMostThree. -/
theorem atMostOneLeaf (g : Graph) (sq : free g)
    (edges : total (shore false) (deg g)=683) (six : ∀ b,Lift62.SixBound g b)
    (three : fullCount g false + fullCount g true=3) :
    leafCount g false + leafCount g true ≤ 1 := by
  have a:=side g sq false (Lift62.budget_of_six g false edges (six false))
  have other : total (shore true) (deg g)=683 := (Lift62.equal_degree_sums g true).trans edges
  have b:=side g sq true (Lift62.budget_of_six g true other (six true))
  simp only [Bool.not_false,Bool.not_true] at a b
  omega

#print axioms side
#print axioms atMostOneLeaf
end Leaf62
