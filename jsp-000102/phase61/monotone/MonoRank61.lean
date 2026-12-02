import Std

namespace MonoRank61

abbrev V := Fin 128

def pts : List V := List.finRange 128

def r (x : V) : Nat := ((List.finRange 7).filter (fun i => x.val.testBit i.val)).length

def sub (x y : V) : Prop := x.val &&& y.val = x.val

instance (x y : V) : Decidable (sub x y) := inferInstanceAs (Decidable (x.val &&& y.val = x.val))

def f : Nat → Int
  | 0 => 21 | 1 => 15 | 2 => 6 | 3 => -3 | 4 => -9 | 5 => -9 | 6 => 0 | _ => 21

def size (M : V → Bool) : Nat := (pts.filter M).length

def score (M : V → Bool) : Int := ((pts.filter M).map (fun x => f (r x))).sum

def Downset (M : V → Bool) : Prop :=
  ∀ x y, M y = true → sub x y → M x = true

private def tot {α : Type} (xs : List α) (g : α → Int) : Int := (xs.map g).sum

private theorem tacons {α : Type} (x : α) (xs : List α) (g : α → Int) :
    tot (x::xs) g = g x + tot xs g := rfl

private theorem appendTotal {α : Type} (l k : List α) (g : α → Int) :
    tot (l ++ k) g = tot l g + tot k g := by
  induction l with
  | nil => simp [tot]
  | cons a l ih => simp only [List.cons_append,tacons,ih]; omega

private theorem permTotal {α : Type} {l k : List α} (h : l.Perm k) (g : α → Int) :
    tot l g = tot k g := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp only [tacons,ih]
  | swap x y l => simp only [tacons]; omega
  | trans _ _ h1 h2 => exact h1.trans h2

private theorem sameTotal {α : Type} (l : List α) (a b : α → Int)
    (h : ∀ x ∈ l, a x = b x) : tot l a = tot l b := by
  induction l with
  | nil => rfl
  | cons v vs ih =>
    rw [tacons,tacons,h v (by simp),ih (by intro x hx; exact h x (by simp [hx]))]

private theorem monoCount {α : Type} (l : List α) (A B : α → Bool)
    (h : ∀ x, A x = true → B x = true) :
    (l.filter A).length ≤ (l.filter B).length := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    cases ha : A x <;> cases hb : B x <;> simp [List.filter_cons,ha,hb] <;> first | omega | exact False.elim (by simpa [hb] using h x ha)

private def cash (M : V → Bool) (v : V) : Int := if M v then f (r v) + 6 else 0

private theorem addSix (l : List V) (M : V → Bool) :
    tot l (cash M) = ((l.filter M).map (fun x => f (r x))).sum + 6 * ((l.filter M).length : Int) := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    cases h : M x <;> simp [tacons, cash, List.filter_cons,h] at * <;> omega

private def small := pts.filter (fun x => decide (r x ≤ 2))
private def large := pts.filter (fun x => decide (5 ≤ r x))

/-- A bijection matching actual triples to actual containing four-sets. -/
private def pairs : List (V × V) := [(7,15),(11,27),(13,45),(14,78),(19,23),(21,85),(22,30),(25,29),(26,90),(28,60),(35,43),(37,39),(38,54),(41,57),(42,58),(44,46),(49,53),(50,51),(52,116),(56,120),(67,71),(69,101),(70,102),(73,77),(74,75),(76,92),(81,83),(82,114),(84,86),(88,89),(97,99),(98,106),(100,108),(104,105),(112,113)]

private def expand (L : List (V × V)) := L.flatMap (fun xy => [xy.1,xy.2])

set_option maxRecDepth 20000 in
private theorem partition : pts.Perm (small ++ expand pairs ++ large) := by decide

set_option maxRecDepth 20000 in
private theorem matchRoles :
    ∀ p ∈ pairs, r p.1 = 3 ∧ r p.2 = 4 ∧ sub p.1 p.2 := by decide

private theorem blocks (l : List (V × V)) (g : V → Int)
    (h : ∀ p ∈ l, 0 ≤ g p.1 + g p.2) : 0 ≤ tot (expand l) g := by
  induction l with
  | nil => exact Int.le_refl _
  | cons p ps ih =>
    have tail := ih (by intro v hv; exact h v (by simp [hv]))
    have head := h p (by simp)
    change 0 ≤ g p.1 + (g p.2 + tot (expand ps) g)
    omega

private def cone (y x : V) : Bool := decide (r x ≤ 2 ∨ sub x y)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem bigCone : ∀ y : V, 5 ≤ r y → 45 ≤ (pts.filter (cone y)).length := by decide

/-- Every downset containing ranks 0--2 and having at most 43 members is supported
    below rank 5, since the low ranks together with the cone of a high point contain 45. -/
theorem no_high (M : V → Bool) (down : Downset M)
    (low : ∀ x, r x ≤ 2 → M x = true) (bound : size M ≤ 43) :
    ∀ y, 5 ≤ r y → M y = false := by
  intro y hy
  cases hm : M y with
  | false => rfl
  | true =>
    have inc := monoCount pts (cone y) M (by
      intro x hx
      have hx' : r x ≤ 2 ∨ sub x y := of_decide_eq_true hx
      exact hx'.elim (low x) (down x y hm))
    have hc := bigCone y hy
    change (pts.filter M).length ≤ 43 at bound
    omega

private theorem smallCost (M : V → Bool) (low : ∀ x, r x ≤ 2 → M x = true) :
    tot small (cash M) = 426 := by
  have h := sameTotal small (cash M) (fun x => f (r x)+6) (by
    intro x hx
    have d : r x ≤ 2 := of_decide_eq_true (List.mem_filter.mp hx).2
    simp [cash, low x d])
  rw [h]
  decide

/-- The rank price [21,15,6,-3,-9,-9,0,21] on an actual seven-coordinate downset. -/
theorem bound (M : V → Bool) (m : Nat) (down : Downset M)
    (low : ∀ x, r x ≤ 2 → M x = true) (hm : size M = m) (_min : 40 ≤ m) (max : m ≤ 43) :
    426 - 6*(m:Int) ≤ score M := by
  have high := no_high M down low (by omega)
  have largeCost : tot large (cash M) = 0 := by
    have h := sameTotal large (cash M) (fun _ => 0) (by
      intro x hx
      have d : 5 ≤ r x := of_decide_eq_true (List.mem_filter.mp hx).2
      simp [cash,high x d])
    rw [h]
    decide
  have mid := blocks pairs (cash M) (by
    intro p hp
    have ⟨lo,hi,nest⟩ := matchRoles p hp
    have her : M p.2 = true → M p.1 = true := fun z => down _ _ z nest
    cases hx : M p.1 <;> cases hy : M p.2 <;> simp [cash,hx,hy,lo,hi,f] at * )
  have h := permTotal partition (cash M)
  rw [appendTotal,appendTotal,smallCost M low,largeCost] at h
  have hsum := addSix pts M
  change tot pts (cash M) = score M + 6 * (size M : Int) at hsum
  omega

#print axioms no_high
#print axioms bound
end MonoRank61
