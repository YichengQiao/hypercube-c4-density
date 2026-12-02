import Std

namespace Triad59

/-- Seven-cube edges, in lower endpoint and flipped coordinate order. -/
def edges : List Nat := (List.range 1024).filter fun e => decide (e%8<7) && !(e/8).testBit (e%8)
def tip (e : Nat) := e/8 ^^^ (2^(e%8))
def star (v : Fin 128) (e : Nat) := decide (e/8 = v.val ∨ tip e = v.val)
def apart (v w : Fin 128) : Prop :=
  v ≠ w ∧ ∀ e ∈ edges, ¬ ((e/8 = v.val ∧ tip e = w.val) ∨ (e/8 = w.val ∧ tip e = v.val))
def ct (l : List Nat) (f : Nat → Bool) := (l.map fun e => (f e).toNat).sum
def cross (a b c : Nat → Bool) (e : Nat) := xor (a e) (xor (b e) (c e))

theorem starSeven : ∀ v : Fin 128, ct edges (star v) = 7 := by decide +kernel

private theorem separated {v w : Fin 128} (h : apart v w) {e : Nat} (he : e∈edges)
    (hv : star v e=true) (hw : star w e=true) : False := by
  have ne : v.val ≠ w.val := fun eq => h.1 (Fin.ext eq)
  have nv := h.2 e he
  have a : e/8=v.val ∨ tip e=v.val := of_decide_eq_true hv
  have b : e/8=w.val ∨ tip e=w.val := of_decide_eq_true hw
  rcases a with a|a <;> rcases b with b|b
  · exact ne (a.symm.trans b)
  · exact nv (Or.inl ⟨a,b⟩)
  · exact nv (Or.inr ⟨b,a⟩)
  · exact ne (a.symm.trans b)

private theorem sumThree (l : List Nat) (a b c : Nat → Bool)
    (h : ∀e∈l, (cross a b c e).toNat=(a e).toNat+(b e).toNat+(c e).toNat) :
    ct l (cross a b c)=ct l a+ct l b+ct l c := by
  induction l with
  | nil => rfl
  | cons e t ih =>
    have first := h e (by simp)
    have rest := ih (fun x hx => h x (by simp [hx]))
    simp only [ct,List.map_cons,List.sum_cons] at rest ⊢
    omega

theorem shoreTwentyOne (u v w : Fin 128) (uv : apart u v) (uw : apart u w) (vw : apart v w) :
    ct edges (cross (star u) (star v) (star w))=21 := by
  rw [sumThree,starSeven,starSeven,starSeven]
  · intro e he
    have x := @separated u v uv e he
    have y := @separated u w uw e he
    have z := @separated v w vw e he
    unfold cross
    cases a : star u e <;> cases b : star v e <;> cases c : star w e <;> simp_all

private theorem atMost (a b c : Bool) :
    c.toNat ≤ a.toNat+b.toNat+(xor a (xor b c)).toNat := by
  cases a <;> cases b <;> cases c <;> decide

private theorem bound (l : List Nat) (a b c : Nat → Bool) :
    ct l c ≤ ct l a + ct l b + ct l (cross a b c) := by
  induction l with
  | nil => simp [ct]
  | cons e t ih =>
    have hb := atMost (a e) (b e) (c e)
    simp only [ct,List.map_cons,List.sum_cons,cross] at ih ⊢
    omega

private theorem saturated (l : List Nat) (a b c : Nat → Bool)
    (h : ct l c = ct l a + ct l b + ct l (cross a b c)) :
    ∀e∈l, ((a e=true ∨ b e=true) → c e=true) ∧ ¬(a e=true ∧ b e=true) := by
  induction l with
  | nil => simp
  | cons f l ih =>
    have h1 := atMost (a f) (b f) (c f)
    have h2 := bound l a b c
    have eq1 : (c f).toNat=(a f).toNat+(b f).toNat+(cross a b c f).toNat := by
      simp only [ct,List.map_cons,List.sum_cons,cross] at h h2 ⊢
      omega
    have eq2 : ct l c=ct l a+ct l b+ct l (cross a b c) := by
      simp only [ct,List.map_cons,List.sum_cons] at h h2 ⊢
      omega
    intro e he
    rcases List.mem_cons.mp he with rfl|hl
    · unfold cross at eq1
      cases x : a e <;> cases y : b e <;> cases z : c e <;> simp_all
    · exact ih eq2 e hl

/-- All twelve horizontal switches lie on the three-star cut, with disjoint facets. -/
theorem independent_cover (u v w : Fin 128) (uv : apart u v) (uw : apart u w) (vw : apart v w)
    (a b : Nat → Bool) (ha : ct edges a=4) (hb : ct edges b=8)
    (hf : ct edges (cross a b (cross (star u) (star v) (star w)))=9) :
    ∀e∈edges, ((a e=true ∨ b e=true) → cross (star u) (star v) (star w) e=true)
      ∧ ¬(a e=true ∧ b e=true) := by
  apply saturated
  rw [ha,hb,hf,shoreTwentyOne u v w uv uw vw]

#print axioms starSeven
#print axioms shoreTwentyOne
#print axioms independent_cover
end Triad59

