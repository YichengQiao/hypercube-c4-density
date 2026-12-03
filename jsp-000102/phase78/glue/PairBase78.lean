import Distance78
namespace PairBase78
open Shared78 Core75 Fold75 Bound75 Repair75

def ShrinkN (n:Nat) := ∀ (i j : Axis), i≠j → ∀ f : Nat → Bool,
  part (common i j) (slope f) ≤ n →
  ∃ t, potential i j (slope f) t ∧
    (volume t=0 ∨ 2*volume t+4 ≤ part (common i j) (slope f))

def NoEvenN (n:Nat) := ∀ (g h : Graph) (i j : Axis), i≠j → free g → 683≤edgeCount g →
  oddShores h i → distance g h ≤ n →
  (∀x∈V, even (shape (on h) i j x)=true) → False

abbrev Shrink16 := ShrinkN 16
abbrev NoEven16 := NoEvenN 16

def col (g : Graph) (a:Axis) := total (Edge76.lower a) (fun x=>(on g x a).toNat)
def polarity (g:Graph) (i j:Axis) (v:Nat) :=
  total (common i j) (fun a=> if col g a%2=v then 1 else 0)
def minority (g:Graph)(i j:Axis) := min (polarity g i j 0) (polarity g i j 1)
end PairBase78
