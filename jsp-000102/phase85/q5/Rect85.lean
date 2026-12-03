import Std
namespace Rect85
-- Counting lemmas from Thin69.
def endpoints : List (Nat × Nat) → List Nat
  | [] => []
  | p :: ps => p.1 :: p.2 :: endpoints ps

def count (s : Nat → Bool) (v : List Nat) : Nat :=
  (v.map fun x => (s x).toNat).sum

theorem count_perm (s : Nat → Bool) {u v : List Nat} (h : u.Perm v) :
    count s u = count s v := by
  induction h with
  | nil => rfl
  | cons x h ih => simp [count] at *; omega
  | swap x y l => simp [count]; omega
  | trans h k ih ik => exact ih.trans ik

theorem count_le (s : Nat → Bool) (u : List Nat) : count s u ≤ u.length := by
  induction u with
  | nil => simp [count]
  | cons x u ih => cases h : s x <;> simp [count, h] at * <;> omega

theorem match_charge (s : Nat → Bool) (ps : List (Nat × Nat)) (rest : List Nat)
    (indep : ∀ p ∈ ps, ¬ (s p.1 = true ∧ s p.2 = true)) :
    count s (endpoints ps ++ rest) ≤ ps.length + rest.length := by
  induction ps with
  | nil => simpa [endpoints] using count_le s rest
  | cons p ps ih =>
    have here := indep p (by simp)
    have bound := ih (fun q h => indep q (by simp [h]))
    cases h : s p.1 <;> cases k : s p.2 <;>
      simp [endpoints, count, h, k] at * <;> omega

theorem full (s : Nat → Bool) (v : List Nat) (h : v.length ≤ count s v) :
    ∀ x ∈ v, s x = true := by
  induction v with
  | nil => simp
  | cons a v ih =>
    have bound := count_le s v
    cases ha : s a
    · simp [count,ha] at h bound
      omega
    · have under : v.length ≤ count s v := by simp [count,ha] at *; omega
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact ha
      · exact ih under x hx

/-- A partition by disjoint conflict edges proves the upper bound.
    Equality forces every exposed site, for any such partition. -/
theorem exposed (s : Nat → Bool) (sites rest : List Nat) (ps : List (Nat × Nat))
    (h : (endpoints ps ++ rest).Perm sites)
    (indep : ∀ p ∈ ps, ¬ (s p.1 = true ∧ s p.2 = true)) :
    count s sites ≤ ps.length + rest.length ∧
    (ps.length + rest.length ≤ count s sites → ∀ x ∈ rest, s x = true) := by
  rw [← count_perm s h]
  refine ⟨match_charge s ps rest indep, ?_⟩
  intro sat
  have bound := match_charge s ps [] indep
  apply full s rest
  have cat (u v : List Nat) : (u ++ v).sum = u.sum+v.sum := by
    induction u with
    | nil => simp
    | cons x xs ih => simp [ih,Nat.add_assoc]
  simp [count, cat] at *
  omega

/-- Force only when the whole quota group is saturated. -/
theorem saturated (s : Nat → Bool) (sites rest : List Nat) (ps : List (Nat × Nat))
    (h : (endpoints ps ++ rest).Perm sites)
    (indep : ∀ p ∈ ps, ¬ (s p.1 = true ∧ s p.2 = true))
    (quota other cap : Nat)
    (total : quota ≤ other + count s sites) (upper : other ≤ cap)
    (tight : cap + ps.length + rest.length ≤ quota) :
    ∀ x ∈ rest, s x = true := by
  apply (exposed s sites rest ps h indep).2
  omega

/-- A forbidden rectangle must have an omission outside the forced set. -/
theorem branch (s f : Nat → Bool) (rect : List Nat)
    (forced : ∀ x ∈ rect, f x = true → s x = true)
    (conflict : ¬ (∀ x ∈ rect, s x = true)) :
    ∃ x ∈ rect, f x = false ∧ s x = false := by
  induction rect with
  | nil => simp at conflict
  | cons x r ih =>
    cases e : s x
    · have n : f x = false := by
        cases u : f x
        · rfl
        · have v := forced x (by simp) u
          simp [e] at v
      exact ⟨x, by simp, n, e⟩
    · have q : ¬ (∀ y ∈ r, s y = true) := by
        intro a
        apply conflict
        intro y hy
        rcases List.mem_cons.mp hy with rfl | hy
        · exact e
        · exact a y hy
      obtain ⟨y, hy, fy, sy⟩ := ih (fun z a => forced z (by simp [a])) q
      exact ⟨y, by simp [hy], fy, sy⟩

#print axioms exposed
#print axioms saturated
#print axioms branch

def first (x : Fin 64) := (17102867562262475934 : Nat).testBit x.val
def second (x : Fin 64) := (17102867562265621662 : Nat).testBit x.val
def conflict (h : Fin 64 → Bool) (outer : Nat → Bool) (x : Fin 64) : Prop :=
  h x = true ∧ outer x.val = true ∧ outer (x.val+64) = true

set_option maxRecDepth 9000
set_option maxHeartbeats 4000000
theorem oneSite : ∀ x : Fin 64, first x = true → second x ≠ true → x = 20 := by
  decide +kernel

/-- The horizontal sheets coincide. The premise about the first marking
    expresses its previously established exclusion for the given near facet. -/
theorem compulsory (h : Fin 64 → Bool) (outer : Nat → Bool)
    (noFirst : ∃ x, first x = true ∧ conflict h outer x)
    (valid : ∀ x, second x = true → ¬conflict h outer x) :
    h 20 = true ∧ outer 20 = true ∧ outer 84 = true := by
  obtain ⟨x, f, c⟩ := noFirst
  have k := oneSite x f (fun e => valid x e c)
  subst x
  exact c

#print axioms compulsory

def closedJ (x : Fin 64) := (13687982909391633085 : Nat).testBit x.val
def openJ (x : Fin 64) := (13687982909391632061 : Nat).testBit x.val
def blockedJ (j : Fin 64 → Bool) (outer : Nat → Bool) (x : Fin 64) : Prop :=
  j x = true ∧ outer (2*x.val) = true ∧ outer (2*x.val+1) = true

theorem oneJ : ∀ x : Fin 64, closedJ x = true → openJ x ≠ true → x = 11 := by
  decide +kernel

theorem compulsoryJ (j : Fin 64 → Bool) (outer : Nat → Bool)
    (noClosed : ∃ x, closedJ x = true ∧ blockedJ j outer x)
    (valid : ∀ x, openJ x = true → ¬blockedJ j outer x) :
    j 11 = true ∧ outer 22 = true ∧ outer 23 = true := by
  obtain ⟨x, f, c⟩ := noClosed
  have k := oneJ x f (fun e => valid x e c)
  subst x
  exact c

#print axioms compulsoryJ
end Rect85

