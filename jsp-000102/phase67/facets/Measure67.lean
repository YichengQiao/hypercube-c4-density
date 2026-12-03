import Facet67
namespace Measure67
open Facet67 Shore67
set_option maxRecDepth 12000

def sumOn (xs : List α) (f : α → Nat) : Nat := (xs.map f).sum
def countH (G : Layers) (xs : List Site) : Histo := count G xs
def sumD (G : Layers) (xs : List Site) := sumOn xs (fun x => wt (G x.1 x.2).val)
def localPrice (d : Nat) := [0,0,0,9,21,45,87][d]!
def sumP (G : Layers) (xs : List Site) := sumOn xs (fun x => localPrice (wt (G x.1 x.2).val))

theorem append (xs ys : List α) (f : α → Nat) :
    sumOn (xs++ys) f = sumOn xs f + sumOn ys f := by
  induction xs with
  | nil => simp [sumOn]
  | cons x xs ih => simp [sumOn] at *; omega
theorem split (xs : List Site) (H : V → Bool) (f : Site → Nat) :
    sumOn (xs.filter (fun x => H x.2 == true)) f +
    sumOn (xs.filter (fun x => H x.2 == false)) f = sumOn xs f := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases h : H x.2 <;> simp [sumOn, h] at * <;> omega

private theorem degreeCases (m : V) :
    wt m.val = 0 ∨ wt m.val = 1 ∨ wt m.val = 2 ∨ wt m.val = 3 ∨
    wt m.val = 4 ∨ wt m.val = 5 ∨ wt m.val = 6 := by native_decide +revert

private theorem consCount (G : Layers) (x : Site) (xs : List Site) (i : Nat) :
    countH G (x::xs) i = (if wt (G x.1 x.2).val = i then 1 else 0) + countH G xs i := by
  by_cases eq : wt (G x.1 x.2).val = i <;> simp [countH, count, eq, Nat.add_comm]

theorem measures (G : Layers) (xs : List Site) :
    mass (countH G xs) = xs.length ∧ deg (countH G xs) = sumD G xs ∧
    price (countH G xs) = sumP G xs := by
  induction xs with
  | nil => exact ⟨rfl,rfl,rfl⟩
  | cons x xs ih =>
    unfold mass deg price at *
    simp only [consCount, List.length_cons] at *
    rcases degreeCases (G x.1 x.2) with h|h|h|h|h|h|h <;>
      simp [h, sumD, sumP, sumOn, localPrice] at * <;> omega

def holes (H : V → Bool) := ((List.finRange 64).filter H).length
private theorem addressPerm :
    (allSites.map Prod.snd).Perm (List.finRange 64 ++ List.finRange 64) := by native_decide
theorem siteHoles (H : V → Bool) :
    (allSites.filter (fun x => H x.2 == true)).length = 2 * holes H := by
  have q := (addressPerm.filter H).length_eq
  simp only [List.filter_map, List.length_map,List.filter_append,List.length_append] at q
  simpa [holes,Function.comp_def,Nat.two_mul] using q

private theorem massSplit (xs : List Site) (H : V → Bool) :
    (xs.filter (fun x => H x.2 == true)).length +
    (xs.filter (fun x => H x.2 == false)).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases h : H x.2 <;> simp [h] at * <;> omega

theorem budgets (G : Layers) (H : V → Bool) :
    mass (histogram G H true) = 2*holes H ∧
    mass (histogram G H true) + mass (histogram G H false) = 128 ∧
    deg (histogram G H true) + deg (histogram G H false) = sumD G allSites ∧
    price (histogram G H true) + price (histogram G H false) = sumP G allSites := by
  let a := allSites.filter (fun x => H x.2 == true)
  let b := allSites.filter (fun x => H x.2 == false)
  have za := measures G a
  have ob := measures G b
  have n : allSites.length=128 := by decide
  change mass (countH G a) = _ ∧ mass (countH G a) + mass (countH G b) = _ ∧
    deg (countH G a) + deg (countH G b) = _ ∧ price (countH G a) + price (countH G b) = _
  rw [za.1, ob.1, za.2.1, ob.2.1, za.2.2, ob.2.2]
  exact ⟨siteHoles H,(massSplit _ H).trans n,split _ _ _,split _ _ _⟩

theorem fourShorePrice (G : Layers) (zhou : ∀ l b, sumP G (shore l b) ≤ 792) :
    sumP G allSites ≤ 3168 := by
  unfold sumP allSites
  repeat rw [append]
  have a := zhou false 0
  have b := zhou false 1
  have c := zhou true 0
  have d := zhou true 1
  unfold sumP at a b c d
  omega

#print axioms budgets
#print axioms fourShorePrice
end Measure67
