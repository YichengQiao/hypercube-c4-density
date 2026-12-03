import Parity63
namespace Median64
open Full62 Lift62 Parity63
set_option maxRecDepth 18000
set_option maxHeartbeats 4000000

private theorem chosen (g : Graph) (r : Nat) (hr : complete g r=true) (i : Axis) : on g r i=true :=
  List.all_eq_true.mp hr i (by decide +revert +kernel)

def balanced (v : Axis→Bool) :=
  v 0≠v 1 ∧ v 2≠v 3 ∧ v 4≠v 5 ∧ v 6=true ∧ v 7=true
def allowed (v : Axis→Bool) :=
  ¬(v 0=true ∧ v 1=true) ∧ ¬(v 2=true ∧ v 3=true) ∧ ¬(v 4=true ∧ v 5=true)
def agree (p : Pair) (r : Nat) :=
  ((r.testBit p.1.val==(3:Nat).testBit p.1.val) && (r.testBit p.2.val==(3:Nat).testBit p.2.val)).toNat
def flags (v : Axis→Bool) := total pairs (fun p=>(v p.1 && v p.2).toNat*((agree p 0+agree p 15+agree p 51)%2))
private def digits (a b c d e f g h : Bool) (i : Axis) := [a,b,c,d,e,f,g,h][i.val]!
private def law (v : Axis→Bool) :=
  allowed v → degree v≤5 ∧ (degree v=5 → balanced v) ∧ (degree v=4 → flags v≤3)
private instance (v : Axis→Bool) : Decidable (law v) := by unfold law allowed balanced;infer_instance
private theorem table (a b c d e f g h : Bool) : law (digits a b c d e f g h) := by decide +revert +kernel
private theorem profile (v : Axis→Bool) : law v := by
  have options (i : Axis) : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7:=by decide +revert +kernel
  have eq : v=digits (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) := by
    funext i;rcases options i with h|h|h|h|h|h|h|h <;> subst i <;> rfl
  exact eq ▸ table _ _ _ _ _ _ _ _

/-- Three actual complete cube stars force three disjoint missing-pair requirements. -/
theorem center (g : Graph) (sq : free g) (u : complete g 0=true)
    (v : complete g 15=true) (w : complete g 51=true) :
    deg g 3≤5 ∧ (deg g 3=5 → balanced (on g 3)) ∧ (deg g 3=4 → flags (on g 3)≤3) := by
  apply profile
  constructor
  · intro h
    have a:=chosen g 0 u 1;have b:=chosen g 0 u 0
    exact sq 3 (by decide) 0 1 (by decide) ⟨h.1,h.2,a,b⟩
  constructor
  · intro h
    have a:=chosen g 15 v 3;have b:=chosen g 15 v 2
    exact sq 3 (by decide) 2 3 (by decide) ⟨h.1,h.2,a,b⟩
  · intro h
    have a:=chosen g 51 w 5;have b:=chosen g 51 w 4
    exact sq 3 (by decide) 4 5 (by decide) ⟨h.1,h.2,a,b⟩

theorem exactFive (g : Graph) (sq : free g) (u : complete g 0=true) (v : complete g 15=true)
    (w : complete g 51=true) (low : 4≤deg g 3) (fourPrice : deg g 3=4 → 5≤flags (on g 3)) :
    deg g 3=5 ∧ balanced (on g 3) := by
  obtain ⟨cap,five,four⟩:=center g sq u v w
  have ne : deg g 3≠4 := by intro a;have h:=fourPrice a;have t:=four a;omega
  have h : deg g 3=5 := by omega
  exact ⟨h,five h⟩
#print axioms center
#print axioms exactFive
end Median64
