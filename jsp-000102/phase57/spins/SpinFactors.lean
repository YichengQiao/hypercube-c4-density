import Std

namespace SpinFactors

structure Factor where
  scope : List Nat
  values : Array Int
  deriving Repr, Inhabited

def word : List Nat → (Nat → Bool) → Nat
  | [], _ => 0
  | e::es, g => (g e).toNat + 2 * word es g
def eval (f : Factor) (g : Nat → Bool) : Int := f.values.getD (word f.scope g) 0
def score (fs : List Factor) (g : Nat → Bool) : Int := (fs.map (fun f => eval f g)).sum

/-- Positions of factor coordinates in a containing bag of physical edge variables. -/
structure Projection where
  factor : Factor
  positions : List Nat

def aligned (bag : List Nat) (p : Projection) : Bool :=
  p.positions.all (fun n => decide (n < bag.length)) &&
    ((p.positions.map (fun i => bag.getD i 0)) == p.factor.scope)
def readWord (p : Projection) (w : Nat) : Int :=
  p.factor.values.getD (word p.positions w.testBit) 0
def stop (terms : List Projection) (out : Projection) (w : Nat) : Bool :=
  decide ((terms.map (fun p => readWord p w)).sum ≤ readWord out w)

theorem word_lt (bag : List Nat) (g : Nat → Bool) : word bag g < 2^bag.length := by
  induction bag with
  | nil => change 0<1;decide
  | cons a t ih =>
    change (g a).toNat + 2*word t g < 2^(t.length+1)
    rw [Nat.pow_succ]
    cases h : g a <;> simp only [Bool.toNat_false,Bool.toNat_true] <;> omega

theorem bit_word (bag : List Nat) (g : Nat → Bool) (i : Nat) (h : i<bag.length) :
    (word bag g).testBit i = g (bag.getD i 0) := by
  induction bag generalizing i with
  | nil => simp at h
  | cons a t ih =>
    cases i with
    | zero =>
      rw [List.getD_cons_zero,word,Nat.testBit_zero]
      cases hh : g a <;> simp only [Bool.toNat_false,Bool.toNat_true] <;>
        simp <;> omega
    | succ i =>
      rw [List.getD_cons_succ,word,Nat.testBit_succ]
      have eqn : ((g a).toNat + 2*word t g)/2 = word t g := by
        cases hh : g a <;> simp only [Bool.toNat_false,Bool.toNat_true] <;> omega
      rw [eqn]; apply ih; simpa using h

private theorem word_congr (l : List Nat) (f g : Nat → Bool)
    (h : ∀x∈l,f x=g x) : word l f=word l g := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    change (f a).toNat + 2*word l f = (g a).toNat + 2*word l g
    rw [h a (by simp),ih (fun x hx => h x (by simp [hx]))]
private theorem word_map (l : List Nat) (f : Nat → Nat) (g : Nat → Bool) :
    word (l.map f) g = word l (fun x => g (f x)) := by
  induction l with | nil => rfl | cons x xs ih => simp [word,ih]

theorem read_physical (bag : List Nat) (p : Projection) (g : Nat → Bool)
    (h : aligned bag p=true) : readWord p (word bag g) = eval p.factor g := by
  obtain ⟨valid,names⟩ := Bool.and_eq_true_iff.mp h
  have eqn : p.positions.map (fun i => bag.getD i 0) = p.factor.scope := beq_iff_eq.mp names
  unfold readWord eval
  rw [←eqn,word_map]
  apply congrArg (fun n => p.factor.values.getD n 0)
  apply word_congr; intro i hi
  exact bit_word bag g i (of_decide_eq_true (List.all_eq_true.mp valid i hi))

theorem localUpper (bag : List Nat) (terms : List Projection) (out : Projection)
    (ha : (out::terms).all (aligned bag)=true)
    (h : ∀ w : Fin (2^bag.length), stop terms out w=true) (g : Nat → Bool) :
    score (terms.map Projection.factor) g ≤ eval out.factor g := by
  have valid := List.all_eq_true.mp ha
  have hw := of_decide_eq_true (h ⟨word bag g,word_lt bag g⟩)
  unfold score
  rw [List.map_map]
  have ht : terms.map (fun p => readWord p (word bag g)) =
      terms.map (fun p => eval p.factor g) := by
    apply List.map_congr_left;intro p hp
    exact read_physical bag p g (valid p (by simp [hp]))
  change (terms.map (fun p => readWord p (word bag g))).sum ≤ readWord out (word bag g) at hw
  rw [ht,read_physical bag out g (valid out (by simp))] at hw
  exact hw

#print axioms localUpper
end SpinFactors
