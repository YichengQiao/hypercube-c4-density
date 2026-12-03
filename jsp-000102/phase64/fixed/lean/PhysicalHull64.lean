import Hull64
namespace PhysicalHull64

structure Quad where
  a : Nat
  b : Nat
  c : Nat
  d : Nat
  deriving Repr, Inhabited

def Quad.items (q : Quad) := [q.a,q.b,q.c,q.d]
def key (q : Quad) := q.items.mergeSort (fun (a b : Nat) => decide (a ≤ b))

/-- The 448 numbered horizontal slots each have a bottom and a top edge.
    The physical bit keys are the first 896 DIMACS numbers. -/
def slot (g : Nat → Bool) (j : Nat) : Int :=
  (if g (1+j) then 1 else 0) + (if g (449+j) then 1 else 0)

def orbitSum (g : Nat → Bool) (orbits : List Quad) (i : Nat) : Int :=
  (((orbits.getD i default).items).map (slot g)).sum

def positions (orbits frame : List Quad) (c : Hull64.Cell) : Bool :=
  (orbits.length == 112) && (frame.length == 32) && c.slots.all (fun s =>
    decide (s.orbit < orbits.length ∧ s.localIdx < frame.length) &&
    (key (orbits.getD s.orbit default) == key (frame.getD s.localIdx default)))

/-- Every four-cube here is an actual translated restriction of the physical
    graph. The condition says its 32 observed slot multiplicities are in the
    exported local optimum table, once for each of the four translates. -/
def Projects (g : Nat → Bool) (frame : List Quad) (c : Hull64.Cell) : Prop :=
  ∃ a ∈ c.table, ∃ b ∈ c.table, ∃ d ∈ c.table, ∃ e ∈ c.table,
    ∀ j, j < frame.length →
      let q := frame.getD j default
      slot g q.a = Hull64.occupancy a j ∧ slot g q.b = Hull64.occupancy b j ∧
      slot g q.c = Hull64.occupancy d j ∧ slot g q.d = Hull64.occupancy e j

private theorem equalSum {a b : List Int} (h : a.Perm b) : a.sum=b.sum := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp [ih]
  | swap x y l => simp [Int.add_left_comm]
  | trans _ _ h₁ h₂ => exact h₁.trans h₂

theorem project (g : Nat → Bool) (orbits frame : List Quad) (c : Hull64.Cell)
    (ok : positions orbits frame c = true) (h : Projects g frame c) :
    Hull64.Admits (orbitSum g orbits) c := by
  obtain ⟨a,ha,b,hb,d,hd,e,he,proj⟩ := h
  refine ⟨a,ha,b,hb,d,hd,e,he,?_⟩
  intro s hs
  obtain ⟨_,all⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨bounds,equiv⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp all s hs)
  have bd : s.orbit < orbits.length ∧ s.localIdx < frame.length := of_decide_eq_true bounds
  let left := orbits.getD s.orbit default
  let right := frame.getD s.localIdx default
  have hh : key left = key right := beq_iff_eq.mp equiv
  have hp : left.items.Perm right.items := by
    apply (List.mergeSort_perm left.items _).symm.trans
    change (key left).Perm right.items
    rw [hh]
    exact List.mergeSort_perm right.items _
  have sums := equalSum (hp.map (slot g))
  obtain ⟨qa,qb,qc,qd⟩ := proj s.localIdx bd.2
  change (left.items.map (slot g)).sum = _
  rw [sums]
  change slot g right.a + (slot g right.b + (slot g right.c + (slot g right.d + 0))) = _
  change slot g right.a = _ at qa
  change slot g right.b = _ at qb
  change slot g right.c = _ at qc
  change slot g right.d = _ at qd
  omega

#print axioms project
end PhysicalHull64

