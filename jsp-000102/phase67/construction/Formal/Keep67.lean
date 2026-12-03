import Std

namespace Keep67

def sigma (xs : List α) (f : α → Int) : Int := (xs.map f).sum

private theorem addSigma (xs : List α) (f g : α → Int) :
    sigma xs (fun x => f x + g x) = sigma xs f + sigma xs g := by
  induction xs with
  | nil => simp [sigma]
  | cons x xs ih =>
    simp only [sigma, List.map_cons, List.sum_cons] at *
    omega

private theorem monoSigma (xs : List α) (f g : α → Int)
    (h : ∀ x ∈ xs, f x ≤ g x) : sigma xs f ≤ sigma xs g := by
  induction xs with
  | nil => simp [sigma]
  | cons x xs ih =>
    have hx := h x (by simp)
    have ht := ih (fun y hy => h y (by simp [hy]))
    simp only [sigma, List.map_cons, List.sum_cons] at *
    omega

private theorem mulSigma (xs : List α) (a : Int) (f : α → Int) :
    sigma xs (fun x => a * f x) = a * sigma xs f := by
  induction xs with
  | nil => simp [sigma]
  | cons x xs ih =>
    simp only [sigma, List.map_cons, List.sum_cons] at *
    rw [ih, Int.mul_add]

private theorem crossSigma (xs : List α) (ys : List β) (q : α → β → Int) :
    sigma xs (fun x => sigma ys (q x)) =
      sigma ys (fun y => sigma xs (fun x => q x y)) := by
  induction xs with
  | nil =>
    induction ys with
    | nil => simp [sigma]
    | cons y ys ih => simpa [sigma] using ih
  | cons x xs ih =>
    change sigma ys (q x) + sigma xs (fun z => sigma ys (q z)) =
      sigma ys (fun y => q x y + sigma xs (fun z => q z y))
    rw [ih, addSigma]

def flag (b : Bool) : Int := if b then 1 else 0

def incidenceLoad (rows : List β) (weight : β → Nat) (belongs : α → β → Bool)
    (e : α) := sigma rows (fun r => if belongs e r then (weight r : Int) else 0)

def correction (unit load : Int) (kept : Bool) : Int :=
  if kept then unit - load else max 0 (unit - load)

-- Every unforced edge can take either value independently in this inequality.
theorem weakDual (edges : List α) (rows : List β) (scale : Nat)
    (weight cap : β → Nat) (belongs : α → β → Bool) (kept pick : α → Bool)
    (keep : ∀ e ∈ edges, kept e = true → pick e = true)
    (capacity : ∀ r ∈ rows, sigma edges (fun e => if belongs e r then flag (pick e) else 0) ≤ (cap r : Int)) :
    (scale : Int) * sigma edges (fun e => flag (pick e)) ≤
      sigma rows (fun r => (weight r : Int) * (cap r : Int)) +
      sigma edges (fun e => correction scale (incidenceLoad rows weight belongs e) (kept e)) := by
  let q := fun e r => if belongs e r then (weight r : Int) * flag (pick e) else 0
  have decomp : ∀ e, sigma rows (q e) = incidenceLoad rows weight belongs e * flag (pick e) := by
    intro e
    unfold incidenceLoad
    rw [Int.mul_comm, ← mulSigma]
    congr 1
    funext r
    cases h:belongs e r <;> simp [h,q,Int.mul_comm]
  have lower := monoSigma edges (fun e => (scale : Int) * flag (pick e))
    (fun e => sigma rows (q e) + correction scale (incidenceLoad rows weight belongs e) (kept e)) (by
      intro e he
      dsimp only
      rw [decomp]
      cases hk : kept e
      · cases hp : pick e <;> simp [flag, correction] <;> omega
      · have hp := keep e he hk
        simp [hp,flag,correction] <;> omega)
  rw [mulSigma, addSigma, crossSigma] at lower
  have upper := monoSigma rows (fun r => sigma edges (fun e => q e r))
    (fun r => (weight r : Int) * (cap r : Int)) (by
      intro r hr
      have eq : (fun e => q e r) = (fun e => (weight r : Int) *
          (if belongs e r then flag (pick e) else 0)) := by
        funext e
        cases h:belongs e r <;> simp [h,q]
      dsimp only
      rw [eq,mulSigma]
      exact Int.mul_le_mul_of_nonneg_left (capacity r hr) (by omega))
  omega

#print axioms weakDual
end Keep67
