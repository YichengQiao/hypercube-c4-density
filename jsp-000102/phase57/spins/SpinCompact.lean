import SpinFactors

namespace SpinCompact
open SpinFactors
def atWord (code w : Nat) : Int := (Int.ofNat ((code >>> (8*w)) % 256)) - 128
def expand (ns : List Nat) (code : Nat) : Factor :=
  ⟨ns,Array.ofFn (fun (i : Fin (2^ns.length)) => atWord code i.val)⟩
theorem expanded (ns : List Nat) (code : Nat) (g : Nat → Bool) :
    eval (expand ns code) g = atWord code (word ns g) := by
  let f := fun (i : Fin (2^ns.length)) => atWord code i.val
  have h : word ns g < (Array.ofFn f).size := by rw [Array.size_ofFn];exact word_lt ns g
  change (Array.ofFn f).getD (word ns g) 0 = _
  rw [Array.getD,dif_pos h]
  exact Array.getElem_ofFn h

structure View where
  positions : List Nat
  code : Nat
def get (v : View) (w : Nat) := atWord v.code (word v.positions w.testBit)
def check (ts : List View) (out : View) (w : Nat) :=
  decide ((ts.map fun v => get v w).sum ≤ get out w)

private theorem rewMap (l : List Nat) (bag : List Nat) (g : Nat → Bool)
    (h : ∀i∈l,i<bag.length) :
    word l (word bag g).testBit = word (l.map (fun i => bag.getD i 0)) g := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    change ((word bag g).testBit x).toNat + 2*word l (word bag g).testBit =
      (g (bag.getD x 0)).toNat + 2*word (l.map _) g
    rw [bit_word bag g x (h x (by simp)),ih fun i hi => h i (by simp [hi])]

def projected (bag : List Nat) (f : Factor) (view : View) :=
  view.positions.all (fun i => decide (i<bag.length)) &&
    ((view.positions.map (fun i => bag.getD i 0)) == f.scope)
theorem convert (bag : List Nat) (f : Factor) (v : View) (g : Nat → Bool)
    (h : projected bag f v=true)
    (same : eval f g = atWord v.code (word f.scope g)) :
    get v (word bag g) = eval f g := by
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp h
  unfold get
  rw [rewMap v.positions bag g (fun i h => of_decide_eq_true (List.all_eq_true.mp a i h)),
      beq_iff_eq.mp b,same]

theorem smallTable (f : Factor) (code : Nat) (g : Nat → Bool)
    (ok : ∀i : Fin (2^f.scope.length), f.values.getD i.val 0=atWord code i.val) :
    eval f g=atWord code (word f.scope g) := ok ⟨word f.scope g, word_lt f.scope g⟩

theorem compactUpper (bag : List Nat) (fs : List Factor) (vs : List View)
    (fout : Factor) (out : View) (g : Nat → Bool)
    (left : fs.map (fun f => eval f g) = vs.map (fun v => get v (word bag g)))
    (right : get out (word bag g)=eval fout g)
    (h : ∀ w : Fin (2^bag.length), check vs out w=true) :
    score fs g ≤ eval fout g := by
  have h' := of_decide_eq_true (h ⟨word bag g,word_lt bag g⟩)
  change (vs.map fun v => get v (word bag g)).sum ≤ get out (word bag g) at h'
  unfold score; rw [left,←right];exact h'
end SpinCompact
