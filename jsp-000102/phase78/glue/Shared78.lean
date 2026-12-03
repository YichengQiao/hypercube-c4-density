import Glue77
namespace Shared78
open Core75 Fold75 Bound75 Repair75
def common (i j : Axis) := axes.filter fun a => a≠i ∧ a≠j
def part (L : List Axis) (E : Lab) :=
  total L (fun a => total (Edge76.lower a) (fun x => (E x a).toNat))
def diff (g h : Graph) : Lab := fun x a => on g x a ^^ on h x a
def slope (f : Nat → Bool) : Lab := fun x a => f x ^^ f (step x a)
def volume (f : Nat → Bool) := total V (fun x => (f x).toNat)
def potential (i j : Axis) (E : Lab) (f : Nat → Bool) :=
  ∀ x∈V, ∀a∈common i j, E x a = slope f x a
def allOdd (h : Graph) := ∀x∈V, ∀a b : Axis, a≠b → even (shape (on h) a b x)=false
def distance (g h : Graph) := delta g h + delta h g
def Shrink := ∀ (i j : Axis), i≠j → ∀ f : Nat → Bool,
  part (common i j) (slope f) ≤ 14 →
  ∃ t, potential i j (slope f) t ∧ Glue77.profile (volume t) ≤ part (common i j) (slope f)
def NoEven := ∀ (g r h : Graph) (i j : Axis), i≠j → free g → 683≤edgeCount g →
  oddShores r i → delta r g=3 → distance g h ≤ 17 →
  (∀x∈V, even (shape (on h) i j x)=true) → False
def FullLimit := ∀h:Graph, allOdd h → edgeCount h≤682
end Shared78
