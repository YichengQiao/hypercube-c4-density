import Tables70
import Tight69
import Near70
import Balanced70
import Previous70

namespace Proof70
open Tables70 Holes68 Holes68.Physical
set_option maxRecDepth 12000
set_option maxHeartbeats 2000000

def boardKey (c : Wired) : Key := (c.board.holes,c.board.goals)
def negative := Tight69.cases ++ Near70.cases ++ Balanced70.cases ++ Previous70.cases

theorem noBoard (c : Wired) (mem : c ∈ negative) (a b : Nat → Bool)
    (sq : squareFree c.board.holes a b) : ¬ goalsMet c.board.goals a b := by
  simp only [negative, List.mem_append] at mem
  rcases mem with ((h | h) | h) | h
  · exact Tight69.noPhysicalBoard c h a b sq
  · exact Near70.noPhysicalBoard c h a b sq
  · exact Balanced70.noPhysicalBoard c h a b sq
  · exact Previous70.noPhysicalBoard c h a b sq

def census : Bool :=
  let rejected := negative.map boardKey
  charts.all (fun c => realized.contains c || rejected.contains c)

theorem complete : negative.length = 700 ∧ census = true := by native_decide

def Possible (k : Key) := ∃ a b, squareFree k.1 a b ∧ goalsMet k.2 a b

theorem classify (k : Key) (mem : k ∈ charts) (ok : Possible k) :
    k ∈ realized := by
  have claim := complete.2
  unfold census at claim
  have step := List.all_eq_true.mp claim k mem
  simp only [Bool.or_eq_true, List.contains_iff_mem, List.mem_map] at step
  rcases step with h | ⟨c,hc,h⟩
  · exact h
  · subst k
    obtain ⟨a,b,hf,hg⟩ := ok
    exact False.elim (noBoard c hc a b hf hg)

/-- Inverse coordinate changes must allow the corresponding horizontal sheets. -/
def InEveryFrame (k : Key) : Prop :=
  ∀ l ∈ charts, ∀ p t, carries l k p t = true → Possible l

theorem rawBalanced (r : List Nat) (hr : r ∈ rows)
    (good : InEveryFrame (key r)) (j : Fin 6) (b : Bool) :
    Balance69.half (key r).1 j.val b = 6 := by
  obtain ⟨mem,car,toBalance⟩ := mapped r hr
  have all := toBalance (classify _ mem (good _ mem _ _ car))
  unfold balanced at all
  have same := List.all_eq_true.mp all j.val (List.mem_range.mpr j.isLt)
  simp only [Bool.and_eq_true, beq_iff_eq] at same
  cases b
  · exact same.1
  · exact same.2

#print axioms complete
#print axioms classify
#print axioms rawBalanced
end Proof70
