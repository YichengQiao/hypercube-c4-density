import Std

/- The short-stride index maps of pairs.inc after the byte shuffle and
   the 0xd8 permutation of the four 64-bit lanes. -/
namespace Shuffle86

def partner (j d : Nat) : Nat :=
  if d = 16 then 16 * (1 - j/16) + j%16
  else (j/16)*16 + (j ^^^ d) % 16

def retain (k d : Nat) : Nat :=
  if d = 16 then k else
  let localIndex := k % 8
  (k/8)*16 + ((localIndex/d)*2*d + localIndex%d) % 16

def insertZero (k d : Nat) : Nat := (k/d)*2*d + k%d

def test (d k : Nat) : Bool :=
  let a := insertZero k d
  decide (retain k d = a ∧ a + d < 32 ∧
    partner a d = a+d ∧ partner (a+d) d = a)

private theorem table :
    [1,2,4,8,16].all (fun d => (List.range 16).all (test d)) := by decide

theorem indices (d k : Nat) (hd : d ∈ [1,2,4,8,16]) (hk : k < 16) :
    let a := insertZero k d
    retain k d = a ∧ a+d < 32 ∧ partner a d = a+d ∧ partner (a+d) d = a := by
  have h := List.all_eq_true.mp (List.all_eq_true.mp table d hd) k (List.mem_range.mpr hk)
  exact of_decide_eq_true h

theorem difference (x y : Int) :
    min 127 (max (-128) (max x y - x)) = min 127 (max x y - x) := by omega

def output (j d : Nat) := (j/(2*d))*d + j%d

private theorem recover :
    [1,2,4,8,16].all (fun d => (List.range 32).all (fun j =>
      decide (output j d < 16 ∧
        (j = retain (output j d) d ∨ j = retain (output j d) d + d)))) := by decide

theorem coverage (d j : Nat) (hd : d ∈ [1,2,4,8,16]) (hj : j < 32) :
    output j d < 16 ∧ (j = retain (output j d) d ∨ j = retain (output j d) d + d) := by
  have h := List.all_eq_true.mp (List.all_eq_true.mp recover d hd) j (List.mem_range.mpr hj)
  exact of_decide_eq_true h

#print axioms coverage
#print axioms indices
#print axioms difference
end Shuffle86
