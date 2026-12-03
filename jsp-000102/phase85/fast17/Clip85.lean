import Std
namespace Clip85

/-- Signed-byte saturating addition in integer notation. -/
def plus (x y : Int) : Int := min 127 (max (-128) (x+y))

/-- Merge disjoint factors. A and B count their available unit rewards.
    They upper-bound both inputs, whether exact or previously clipped. -/
theorem combine (x y a b : Int) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hx : x ≤ a) (hy : y ≤ b) (cap : a+b ≤ 57) :
    -128 ≤ plus x y ∧ x+y ≤ plus x y ∧ plus x y ≤ a+b := by
  unfold plus
  omega

def paid (best chosen : Int) : Int := min 127 (best-chosen)

/-- A clipped penalty can be subtracted from the maximum to recover
    an upper bound on the score at either branch. -/
theorem branch (x y : Int) :
    let best := max x y
    0 ≤ paid best x ∧ paid best x ≤ 127 ∧ x ≤ best - paid best x := by
  simp only [paid]
  omega

/-- Recursive bound for a fixed assignment in a binary elimination tree.
    Width, individual table addresses and the number of terms are arbitrary. -/
inductive Trace where
  | term (score : Int) (allowance : Nat)
  | sum (left right : Trace)
  | pick (child : Trace) (other : Int)

def budget : Trace → Nat
  | .term _ a => a
  | .sum s t => budget s + budget t
  | .pick s _ => budget s

def actual : Trace → Int
  | .term x _ => x
  | .sum s t => actual s + actual t
  | .pick s _ => actual s

def message : Trace → Int
  | .term x _ => x
  | .sum s t => plus (message s) (message t)
  | .pick s y => max (message s) y

def cost : Trace → Int
  | .term _ _ => 0
  | .sum s t => cost s + cost t
  | .pick s y => cost s + paid (max (message s) y) (message s)

def Legal : Trace → Prop
  | .term x a => -128 ≤ x ∧ x ≤ (a:Int)
  | .sum s t => Legal s ∧ Legal t
  | .pick s y => Legal s ∧ y ≤ (budget s:Int)

theorem upper (s : Trace) (h : Legal s) (cap : budget s ≤ 57) :
    actual s + cost s ≤ message s ∧ message s ≤ (budget s:Int) ∧
    -128 ≤ message s ∧ 0 ≤ cost s := by
  induction s with
  | term x a =>
    simp only [actual,cost,message,budget,Legal] at *
    omega
  | sum s t hs ht =>
    simp only [budget,Legal] at cap h
    obtain ⟨us,bs,ls,ks⟩ := hs h.1 (by omega)
    obtain ⟨ut,bt,lt,kt⟩ := ht h.2 (by omega)
    have q := combine (message s) (message t) (budget s) (budget t)
      (by omega) (by omega) bs bt (by omega)
    simp only [actual,cost,message,budget]
    omega
  | pick s y ih =>
    simp only [budget,Legal] at cap h
    obtain ⟨u,b,l,k⟩ := ih h.1 cap
    have q := branch (message s) y
    dsimp only at q
    simp only [actual,cost,message,budget]
    omega
#print axioms upper
end Clip85
