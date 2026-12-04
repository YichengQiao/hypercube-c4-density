import Std

namespace Links89

def flip (x i : Nat) := x ^^^ (2^i)
def slot (x i : Nat) := 8 * min x (flip x i) + i
/-- All edge codes in each square through the given deletion. -/
def around (e : Nat) : List (List Nat) :=
  let x := e/8
  let i := e%8
  ((List.range 8).erase i).map fun j =>
    [e,slot (flip x j) i,slot x j,slot (flip x i) j]

/-- A slot can use two deletion payers only on different blockers.
If both deletion slots were on the same square with the addition,
they would be alternative payers for a single blocker. -/
def contacts (e : Nat) : List Nat :=
  (around 0).flatMap fun f =>
    if f.contains e then [] else f.tail.filter fun a =>
      (around e).any fun g => g.tail.contains a

theorem parallel_slots : contacts 48 = [16,32] := by decide
theorem incident_slots : contacts 1 = [2,3,4,5,6,7] := by decide
theorem cross_slots : contacts 33 = [1,32,2] := by decide

def distant : List Nat :=
  [16,112,240,496,1008,2032,97,225,481,993,2017]
theorem zero : ∀ e ∈ distant, contacts e = [] := by
  intro e h
  simp [distant] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

abbrev Graph := Nat → Bool

def Paid (H : Graph) (e a : Nat) : Prop :=
  ∀ f ∈ around e, a ∈ f → ∀ j ∈ f, j ≠ a → H j = true

def Supported (H A : Graph) (e : Nat) : Prop :=
  ∀ a ∈ contacts e, A a = true → H a = false ∧ Paid H 0 a ∧ Paid H e a

def FreeAt (H : Graph) (e : Nat) : Prop :=
  ∀ f ∈ around e, ∃ j ∈ f, H j = false

theorem parallel (H A : Graph) (hs : Supported H A 48) (hf : FreeAt H 1) :
    ((contacts 48).filter A).length ≤ 1 := by
  have no : ¬(A 16 = true ∧ A 32 = true) := by
    rintro ⟨b,c⟩
    obtain ⟨_,p,q⟩ := hs 16 (by rw [parallel_slots]; simp) b
    obtain ⟨_,r,t⟩ := hs 32 (by rw [parallel_slots]; simp) c
    have h1 := p [0,16,1,9] (by decide) (by decide) 1 (by decide) (by decide)
    have h2 := r [0,32,2,10] (by decide) (by decide) 2 (by decide) (by decide)
    have h3 := q [48,16,18,26] (by decide) (by decide) 18 (by decide) (by decide)
    have h4 := t [48,32,33,41] (by decide) (by decide) 33 (by decide) (by decide)
    obtain ⟨j,k,a⟩ := hf [1,33,2,18] (by decide)
    simp at k
    rcases k with rfl|rfl|rfl|rfl <;> simp_all
  rw [parallel_slots]
  cases b : A 16 <;> cases c : A 32 <;> simp_all

theorem cross (H A : Graph) (hs : Supported H A 33) :
    ((contacts 33).filter A).length ≤ 2 := by
  have no : ¬(A 1 = true ∧ A 2 = true) := by
    rintro ⟨b,c⟩
    have absent := (hs 1 (by rw [cross_slots]; simp) b).1
    have q := (hs 2 (by rw [cross_slots]; simp) c).2.2
    have present := q [33,1,2,18] (by decide) (by decide) 1 (by decide) (by decide)
    simp_all
  rw [cross_slots]
  cases b : A 1 <;> cases c : A 2 <;> cases d : A 32 <;> simp_all

/-- At zero, incident slots are exactly coordinate numbers. An unordered
pair of such numbers names its physical coordinate square uniquely. -/
def Limited (A : Graph) (allowed : Option (Nat × Nat)) : Prop :=
  ∀ i j, i < 8 → j < 8 → i ≠ j → A i = true → A j = true →
     allowed = some (min i j, max i j)

theorem incident (A : Graph) (allowed : Option (Nat × Nat))
    (h : Limited A allowed) :
    ((contacts 1).filter A).length ≤ if allowed.isSome then 2 else 1 := by
  let xs := (contacts 1).filter A
  have good : ∀ i ∈ xs, i < 8 ∧ A i = true := by
    intro i hi
    obtain ⟨m,a⟩ := List.mem_filter.mp hi
    rw [incident_slots] at m
    simp at m
    exact ⟨by omega, a⟩
  have nd : xs.Nodup := by
    unfold xs
    rw [incident_slots]
    exact List.Pairwise.filter A (by decide)
  change xs.length ≤ _
  generalize ee : xs = ys at good nd ⊢
  cases ys with
  | nil => simp
  | cons i ys =>
    cases ys with
    | nil => split <;> simp
    | cons j ys =>
      have a := good i (by simp)
      have b := good j (by simp)
      have d := (List.nodup_cons.mp nd)
      have ij : i ≠ j := fun eq => d.1 (by simp [eq])
      have e := h i j a.1 b.1 ij a.2 b.2
      cases ys with
      | nil => simp [e]
      | cons k zs =>
        have c := good k (by simp)
        have ik : i ≠ k := fun eq => d.1 (by simp [eq])
        have jk : j ≠ k := fun eq => (List.nodup_cons.mp d.2).1 (by simp [eq])
        have f := h i k a.1 c.1 ik a.2 c.2
        have eq := Prod.mk.inj (Option.some.inj (e.symm.trans f))
        omega

#print axioms incident
#print axioms zero
#print axioms parallel
#print axioms cross
end Links89
