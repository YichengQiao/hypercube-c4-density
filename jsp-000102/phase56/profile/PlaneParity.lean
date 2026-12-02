import Std

namespace Q8PlaneParity
abbrev Graph := Nat → Bool
abbrev Ax := Fin 8
abbrev Face := Nat × Nat × Nat × Nat
def anchors (i : Ax) := (List.range 256).filter fun x => !x.testBit i.val
def bases (i j : Ax) := (anchors i).filter fun x => !x.testBit j.val
def boundary (i j : Ax) (x : Nat) : Face :=
  (8*x+i.val, 8*(x+2^j.val)+i.val, 8*x+j.val, 8*(x+2^i.val)+j.val)
def faceBit (g : Graph) : Face → Bool
  | (a,b,c,d) => xor (xor (g a) (g b)) (xor (g c) (g d))
def par {α : Type} (l : List α) (f : α → Bool) : Bool :=
  match l with
  | [] => false
  | x::xs => xor (f x) (par xs f)
def plane (g : Graph) (i j : Ax) := par (bases i j) fun x => !(faceBit g (boundary i j x))
def col (g : Graph) (i : Ax) := par (anchors i) fun x => g (8*x+i.val)
def colCount (g : Graph) (i : Ax) := ((anchors i).filter fun x => g (8*x+i.val)).length
def isA (g : Graph) := ∃ h : Ax, ∀ i : Ax, colCount g i = if i=h then 88 else 85

private theorem xc (a b : Bool) : xor a b = xor b a := by cases a <;> cases b <;> rfl
private theorem assoc (a b c : Bool) : xor a (xor b c) = xor (xor a b) c := by
  cases a <;> cases b <;> cases c <;> rfl
private theorem mix (a b c d : Bool) : xor (xor a b) (xor c d) = xor (xor a c) (xor b d) := by
  cases a <;> cases b <;> cases c <;> cases d <;> rfl
private theorem pp {α : Type} {l r : List α} (h : l.Perm r) (f : α → Bool) : par l f = par r f := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [par,ih]
  | swap a b l => change xor _ (xor _ _) = xor _ (xor _ _); rw [assoc,xc (f b) (f a),←assoc]
  | trans _ _ ih1 ih2 => exact ih1.trans ih2
private theorem pa {α : Type} (l r : List α) (f : α → Bool) :
    par (l++r) f = xor (par l f) (par r f) := by
  induction l with
  | nil => simp [par]
  | cons a l ih => change xor (f a) (par (l++r) f) = _; rw [ih,assoc]; rfl
private theorem pm {α β : Type} (l : List α) (f : α → β) (g : β → Bool) :
    par (l.map f) g = par l (fun x => g (f x)) := by
  induction l with | nil => rfl | cons a l ih => simp [par,ih]
private theorem px {α : Type} (l : List α) (f g : α → Bool) :
    par l (fun x => xor (f x) (g x)) = xor (par l f) (par l g) := by
  induction l with | nil => rfl | cons a l ih => simp only [par,ih]; exact mix .. 
private theorem congr_par {α : Type} (l : List α) (f g : α → Bool)
    (h : ∀ x ∈ l, f x = g x) : par l f = par l g := by
  induction l with
  | nil => rfl
  | cons x l ih => simp [par,h x (by simp),ih (fun y hy => h y (by simp [hy]))]

private def alt : Nat → Bool | 0 => false | n+1 => !(alt n)
private theorem pc {α : Type} (l : List α) (f : α → Bool) :
    par l f = alt ((l.filter f).length) := by
  induction l with
  | nil => rfl
  | cons x l ih => cases h : f x <;> simp [par,List.filter_cons,alt,h,ih]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem indices : ∀ (i j : Ax), i ≠ j →
    ((anchors i).filter fun x => x.testBit j.val) = (bases i j).map (fun x => x+2^j.val) ∧
    (bases i j).length = 64 := by decide +kernel

private theorem commute (i j : Ax) : bases i j = bases j i := by
  simp [bases, anchors, List.filter_filter, Function.comp_def, Bool.and_comm]

private theorem colPair (g : Graph) (i j : Ax) (hne : i≠j) :
    par (bases i j) (fun x => xor (g (8*x+i.val)) (g (8*(x+2^j.val)+i.val))) = col g i := by
  rw [px, xc]
  have h := pp (List.filter_append_perm (fun x : Nat => x.testBit j.val) (anchors i)) (fun x => g (8*x+i.val))
  rw [pa,(indices i j hne).1,pm] at h
  exact h

private theorem noNegCost (i j : Ax) (hne : i≠j) (f : Nat → Bool) :
    par (bases i j) (fun x => !(f x)) = par (bases i j) f := by
  have eqn := px (bases i j) (fun _ => true) f
  have even : par (bases i j) (fun _ => true) = false := by
    rw [pc]
    have z : ∀ l : List Nat, (l.filter fun _ => true) = l := by
      intro l; induction l with | nil => rfl | cons a l ih => simp [ih]
    rw [z, (indices i j hne).2]; rfl
  simpa [even] using eqn

/-- Parity of the sixty-four even-occupancy flags in one physical plane family. -/
theorem plane_eq (g : Graph) (i j : Ax) (hne : i≠j) :
    plane g i j = xor (col g i) (col g j) := by
  unfold plane
  rw [noNegCost i j hne]
  change par (bases i j) (fun x => xor
    (xor (g (8*x+i.val)) (g (8*(x+2^j.val)+i.val)))
    (xor (g (8*x+j.val)) (g (8*(x+2^i.val)+j.val)))) = _
  rw [px,colPair g i j hne,commute i j,colPair g j i (Ne.symm hne)]

def axPairs : List (Ax × Ax) := (List.finRange 8).flatMap fun i =>
  ((List.finRange 8).filter fun j => decide (i<j)).map fun j => (i,j)

theorem raw_plane (g : Graph) (i j : Ax) (hne : i≠j) :
    par (bases i j) (fun x => faceBit g (boundary i j x)) = xor (col g i) (col g j) := by
  rw [← plane_eq g i j hne]
  exact (noNegCost i j hne _).symm
private theorem diff {p : Ax×Ax} (hp : p∈axPairs) : p.1 ≠ p.2 := by
  obtain ⟨i,_,hm⟩ := List.mem_flatMap.mp hp
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hm
  exact Fin.ne_of_lt (of_decide_eq_true (List.mem_filter.mp hj).2)
def oddPlanes (g : Graph) := (axPairs.filter fun p => plane g p.1 p.2).length

theorem seven_odd_planes (g : Graph) (ha : isA g) : oddPlanes g = 7 := by
  obtain ⟨h,hh⟩ := ha
  have ch (i : Ax) : col g i = decide (i≠h) := by
    unfold col; rw [pc]; change alt (colCount g i) = _
    rw [hh]; by_cases hi : i=h <;> simp [hi] <;> rfl
  have eq : (axPairs.filter fun p => plane g p.1 p.2) =
      axPairs.filter fun p => xor (decide (p.1≠h)) (decide (p.2≠h)) := by
    apply List.filter_congr
    intro p hp
    rw [plane_eq g _ _ (diff hp), ch, ch]
  have size : ∀ h : Ax, (axPairs.filter fun p => xor (decide (p.1≠h)) (decide (p.2≠h))).length = 7 := by decide +kernel
  exact (congrArg List.length eq).trans (size h)

/-- Equality of the entire measured square-parity syndrome implies equality of all plane bits.
    Toggling a repair takes even target squares exactly to odd repair boundaries. -/
def represents (r g : Graph) := ∀ i j : Ax, i≠j → ∀ x∈bases i j,
    (!(faceBit g (boundary i j x))) = faceBit r (boundary i j x)

theorem repair_plane (r g : Graph) (h : represents r g) (i j : Ax) (hne : i≠j) :
    plane g i j = xor (col r i) (col r j) := by
  rw [← plane_eq r i j hne]
  unfold plane
  rw [noNegCost i j hne (fun x => faceBit r (boundary i j x))]
  exact congr_par _ _ _ (h i j hne)

def colorCount (r : Graph) := ((List.finRange 8).filter (col r)).length
def crossings (s : Ax → Bool) := (axPairs.filter fun p => xor (s p.1) (s p.2)).length

theorem plane_count_from_colors (r g : Graph) (h : represents r g) :
    oddPlanes g = crossings (col r) := by
  apply congrArg List.length
  apply List.filter_congr
  intro p hp; exact repair_plane r g h p.1 p.2 (diff hp)

#print axioms plane_eq
#print axioms seven_odd_planes
#print axioms plane_count_from_colors
end Q8PlaneParity
