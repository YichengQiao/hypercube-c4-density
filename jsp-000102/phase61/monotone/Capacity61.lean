import Std

namespace Capacity61

set_option maxHeartbeats 12000000
set_option maxRecDepth 10000

abbrev Graph := Nat → Bool

def total (xs : List α) (f : α → Nat) : Nat := (xs.map f).sum

def verts (i j : Fin 7) (b : Bool) : List Nat :=
  (List.range 128).filter fun x => (x.testBit i.val == b) && (x.testBit j.val == b)

def outgoing (i j : Fin 7) (x : Nat) : List Nat :=
  (List.range 7).filter fun k => k != i.val && k != j.val && !x.testBit k

def rank7 (x : Nat) : Nat := total (List.range 7) fun k => (x.testBit k).toNat
def vertical (g : Graph) (x : Nat) : Bool := g (8*x+7)
def horizontal (g : Graph) (top : Bool) (x k : Nat) : Bool := g (8*(x+128*top.toNat)+k)
def hole (g : Graph) (x : Nat) : Nat := (!(vertical g x)).toNat
def holes (g : Graph) (i j : Fin 7) (b : Bool) : Nat := total (verts i j b) (hole g)
def holeRank (g : Graph) (i j : Fin 7) (b : Bool) : Nat :=
  total (verts i j b) fun x => hole g x * rank7 x

def layer (g : Graph) (i j : Fin 7) (b top : Bool) : Nat :=
  total (verts i j b) fun x => total (outgoing i j x) fun k => (horizontal g top x k).toNat

def cellEdges (g : Graph) (i j : Fin 7) (b : Bool) : Nat :=
  total (verts i j b) (fun x => (vertical g x).toNat) +
  layer g i j b false + layer g i j b true

/-- These are actual coordinate squares of axes k and 7. -/
def NoVerticalSquare (g : Graph) (i j : Fin 7) (b : Bool) : Prop :=
  ∀ x ∈ verts i j b, ∀ k ∈ outgoing i j x,
    (vertical g x && vertical g (x+2^k) &&
      horizontal g false x k && horizontal g true x k) = false

/-- Present vertical edges form an upset on the ascending slots of this cell. -/
def MonotoneVertical (g : Graph) (i j : Fin 7) (b : Bool) : Prop :=
  ∀ x ∈ verts i j b, ∀ k ∈ outgoing i j x,
    vertical g x = true → vertical g (x+2^k) = true

private theorem sum_le (l : List α) (f h : α → Nat)
    (hc : ∀ x ∈ l, f x ≤ h x) : total l f ≤ total l h := by
  induction l with
  | nil => simp [total]
  | cons x l ih =>
    have hl := ih (fun z hz => hc z (by simp [hz]))
    have hx := hc x (by simp)
    simp only [total, List.map_cons, List.sum_cons] at hl ⊢
    omega

private theorem sum_add (l : List α) (f h : α → Nat) :
    total l (fun x => f x + h x) = total l f + total l h := by
  induction l with
  | nil => rfl
  | cons x l ih => simp only [total,List.map_cons,List.sum_cons] at ih ⊢; omega

private theorem sum_const (l : List α) (a : Nat) : total l (fun _ => a) = l.length*a := by
  induction l with
  | nil => simp [total]
  | cons x l ih =>
    simp only [total,List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul] at ih ⊢
    omega

private theorem sum_six (l : List α) (f : α → Nat) : total l (fun x => 6*f x) = 6 * total l f := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    simp only [total,List.map_cons,List.sum_cons,Nat.mul_add] at ih ⊢
    omega

/-- One physical square in an ascending slot. -/
theorem slot (lo hi v₀ v₁ : Bool)
    (sq : (v₀ && v₁ && lo && hi) = false) (up : v₀ = true → v₁ = true) :
    lo.toNat + hi.toNat ≤ 1 + (!v₀).toNat := by
  revert sq up
  cases lo <;> cases hi <;> cases v₀ <;> cases v₁ <;> decide

/-- An unrestricted slot, including the correction for two absent verticals. -/
theorem arbitrarySlot (lo hi v₀ v₁ : Bool) (sq : (v₀ && v₁ && lo && hi) = false) :
    lo.toNat + hi.toNat + ((!v₀) && (!v₁)).toNat ≤ 1 + (!v₀).toNat + (!v₁).toNat := by
  revert sq
  cases lo <;> cases hi <;> cases v₀ <;> cases v₁ <;> decide

private theorem counts : ∀ (i j : Fin 7) (b : Bool), i≠j →
    (verts i j b).length = 32 ∧ total (verts i j b) (fun x => (outgoing i j x).length) = 80 := by
  decide +kernel

private theorem rank_table : ∀ (i j : Fin 7),
    (verts i j true).all (fun x => decide ((outgoing i j x).length + rank7 x = 7)) = true := by
  decide +kernel

theorem cell11 (g : Graph) (i j : Fin 7) (different : i ≠ j)
    (sq : NoVerticalSquare g i j true) (up : MonotoneVertical g i j true) :
    cellEdges g i j true + holeRank g i j true ≤ 112 + 6*holes g i j true := by
  let n (x : Nat) := (outgoing i j x).length
  let a (x : Nat) := total (outgoing i j x) fun k => (horizontal g false x k).toNat
  let c (x : Nat) := total (outgoing i j x) fun k => (horizontal g true x k).toNat
  have point (x : Nat) (hx : x ∈ verts i j true) :
      (vertical g x).toNat + a x + c x + hole g x * rank7 x ≤ 1 + n x + 6*hole g x := by
    have hslots := sum_le (outgoing i j x)
      (fun k => (horizontal g false x k).toNat + (horizontal g true x k).toNat)
      (fun _ => 1 + hole g x)
      (fun k hk => slot _ _ _ _ (sq x hx k hk) (up x hx k hk))
    rw [sum_add, sum_const] at hslots
    change a x + c x ≤ n x * (1+hole g x) at hslots
    have hr : n x + rank7 x = 7 := of_decide_eq_true (List.all_eq_true.mp (rank_table i j) x hx)
    cases h : vertical g x <;> simp [hole,h] at hslots ⊢ <;> omega
  have h := sum_le (verts i j true) _ _ point
  simp only [sum_add,sum_six,sum_const,Nat.mul_one] at h
  have hsize := counts i j true different
  change _ + total (verts i j true) a + total (verts i j true) c + _ ≤
    _ + total (verts i j true) n + _ at h
  change _ + total (verts i j true) a + total (verts i j true) c + _ ≤ 112 + _
  unfold n at h
  rw [hsize.1,hsize.2] at h
  exact h

theorem cell11_empty (g : Graph) (i j : Fin 7) (different : i ≠ j)
    (sq : NoVerticalSquare g i j true) (up : MonotoneVertical g i j true)
    (hn : holes g i j true = 0) : cellEdges g i j true ≤ 112 := by
  have h := cell11 g i j different sq up
  omega

private theorem vertical_count (g : Graph) (l : List Nat) :
    total l (fun x => (vertical g x).toNat) + total l (hole g) = l.length := by
  rw [←sum_add]
  have hh : total l (fun x => (vertical g x).toNat + hole g x) = total l (fun _ => 1) := by
    apply congrArg List.sum
    apply List.map_congr_left
    intro x _
    cases h : vertical g x <;> simp [hole,h]
  rw [hh,sum_const,Nat.mul_one]

theorem layerCaps (g : Graph) (i j : Fin 7) (b : Bool) (different : i ≠ j)
    (lo : layer g i j b false ≤ 56) (hi : layer g i j b true ≤ 56) :
    cellEdges g i j b + holes g i j b ≤ 144 := by
  have h := vertical_count g (verts i j b)
  rw [(counts i j b different).1] at h
  unfold cellEdges holes
  omega

theorem cell00 (g : Graph) (i j : Fin 7) (different : i ≠ j)
    (lo : layer g i j false false ≤ 56) (hi : layer g i j false true ≤ 56) :
    cellEdges g i j false + holes g i j false ≤ 144 := layerCaps g i j false different lo hi

/-- A single predicate on all coordinate squares in the physical eight-cube. -/
def NoQ8Square (g : Graph) : Prop :=
  ∀ x < 256, ∀ a : Fin 8, ∀ d : Fin 8, a ≠ d →
    x.testBit a.val = false → x.testBit d.val = false →
    (g (8*x+a.val) && g (8*(x+2^d.val)+a.val) &&
     g (8*x+d.val) && g (8*(x+2^a.val)+d.val)) = false

/-- The subset of absent heavy edges, represented by its seven-bit base, is a downset. -/
def HeavyHolesDown (g : Graph) : Prop :=
  ∀ x < 128, ∀ k < 7, x.testBit k = false →
    vertical g (x+2^k) = false → vertical g x = false

private theorem slotFacts (i j : Fin 7) (b : Bool) (x k : Nat)
    (hx : x ∈ verts i j b) (hk : k ∈ outgoing i j x) : x<128 ∧ k<7 ∧ x.testBit k=false := by
  obtain ⟨hx, _⟩ := List.mem_filter.mp hx
  obtain ⟨hk, hlow⟩ := List.mem_filter.mp hk
  have h0 : x.testBit k = false := by simpa only [Bool.and_eq_true, Bool.not_eq_true'] using
      (Bool.and_eq_true_iff.mp hlow).2
  exact ⟨List.mem_range.mp hx, List.mem_range.mp hk, h0⟩

theorem noVertical_of_noSquare (g : Graph) (sq : NoQ8Square g)
    (i j : Fin 7) (b : Bool) : NoVerticalSquare g i j b := by
  intro x hx k hk
  obtain ⟨hx',hk',hbit⟩ := slotFacts i j b x k hx hk
  have h := sq x (by omega) 7 ⟨k, by omega⟩ (by intro he; have hh := congrArg Fin.val he; simp at hh; omega)
    (Nat.testBit_lt_two_pow (by simpa using hx')) hbit
  simpa [vertical,horizontal] using h

theorem monotone_of_down (g : Graph) (down : HeavyHolesDown g)
    (i j : Fin 7) (b : Bool) : MonotoneVertical g i j b := by
  intro x hx k hk hp
  obtain ⟨hx',hk',hb⟩ := slotFacts i j b x k hx hk
  cases h : vertical g (x+2^k) with
  | false => have hf := down x hx' k hk' hb h; simp [hp] at hf
  | true => rfl

/-- The 11 bound from global predicates on an arbitrary edge selection on Q8. -/
theorem cell11_global (g : Graph) (i j : Fin 7) (different : i≠j)
    (sq : NoQ8Square g) (down : HeavyHolesDown g) :
    cellEdges g i j true + holeRank g i j true ≤ 112 + 6*holes g i j true :=
  cell11 g i j different (noVertical_of_noSquare g sq i j true) (monotone_of_down g down i j true)

#print axioms slot
#print axioms arbitrarySlot
#print axioms cell11
#print axioms cell11_empty
#print axioms cell00
#print axioms cell11_global

end Capacity61

