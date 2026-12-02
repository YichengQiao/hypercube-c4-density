import Std
import Certificate

namespace Q8Directions

open Q8Certificate

abbrev Edge := Vertex × Vertex

/-- For an actual edge this is the unique flipped coordinate, numbered from zero. -/
private def powers : List Nat := [1,2,4,8,16,32,64,128]
def axis (e : Edge) : Nat := powers.idxOf (e.1.val ^^^ e.2.val)

private theorem index_pow : ∀ i : Fin 8, powers.idxOf (2 ^ i.val) = i.val := by decide +kernel

theorem axis_spec {r : Rows} (g : CubeSubgraph r) {u v : Vertex}
    (h : (u,v) ∈ edgeList r) :
    axis (u,v) < 8 ∧ (u.val ^^^ v.val) = 2 ^ axis (u,v) := by
  obtain ⟨i, hi, hi'⟩ := g.singleBit u v ((mem_edgeList r u v).mp h).2
  have ha : axis (u,v) = i := by
    simp only [axis, hi']
    exact index_pow ⟨i,hi⟩
  exact ⟨ha ▸ hi, ha.symm ▸ hi'⟩

def directionCount (r : Rows) (i : Nat) := ((edgeList r).map axis).count i

private def tally (xs : List Nat) : List Nat :=
  [xs.count 0, xs.count 1, xs.count 2, xs.count 3,
   xs.count 4, xs.count 5, xs.count 6, xs.count 7]

private theorem tally_sum (xs : List Nat) (h : ∀ i ∈ xs, i < 8) :
    (tally xs).sum = xs.length := by
  induction xs with
  | nil => decide
  | cons i xs ih =>
    have hi := h i (by simp)
    have ht := ih (fun j hj => h j (by simp [hj]))
    simp [tally] at ht
    have choices : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
    rcases choices with h|h|h|h|h|h|h|h <;> subst i <;> simp [tally, List.count_cons] <;> omega

def descending (r : Rows) : List Nat :=
  (tally ((edgeList r).map axis)).mergeSort (fun a b => decide (a ≥ b))

theorem descending_perm (r : Rows) :
    (descending r).Perm ((List.finRange 8).map fun i => directionCount r i.val) :=
  List.mergeSort_perm _ _

private theorem sum_perm {xs ys : List Nat} (h : xs.Perm ys) : xs.sum = ys.sum := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]
  | swap => simp [Nat.add_left_comm]
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

def A := [88,85,85,85,85,85,85,85]
def B := [87,86,85,85,85,85,85,85]
def C := [86,86,86,85,85,85,85,85]

private theorem eight_entries (xs : List Nat) (h : xs.length = 8) :
    ∃ a b c d e f g k : Nat, xs = [a,b,c,d,e,f,g,k] := by
  cases xs with
  | nil => simp_all
  | cons a xs =>
    cases xs with
    | nil => simp_all
    | cons b xs =>
      cases xs with
      | nil => simp_all
      | cons c xs =>
        cases xs with
        | nil => simp_all
        | cons d xs =>
          cases xs with
          | nil => simp_all
          | cons e xs =>
            cases xs with
            | nil => simp_all
            | cons f xs =>
              cases xs with
              | nil => simp_all
              | cons g xs =>
                cases xs with
                | nil => simp_all
                | cons k xs =>
                  cases xs with
                  | nil => exact ⟨a,b,c,d,e,f,g,k,rfl⟩
                  | cons _ _ => simp at h

theorem classify_counts (xs : List Nat) (hlen : xs.length = 8) (htotal : xs.sum = 683)
    (hs : xs.Pairwise (· ≥ ·)) (hm : ∀ k ∈ xs, 85 ≤ k) :
    xs = A ∨ xs = B ∨ xs = C := by
  obtain ⟨a,b,c,d,e,f,g,k,rfl⟩ := eight_entries xs hlen
  simp at htotal
  have h1 := (List.pairwise_cons.mp hs).1 _ (List.Mem.head _)
  replace hs := (List.pairwise_cons.mp hs).2
  have h2 := (List.pairwise_cons.mp hs).1 _ (List.Mem.head _)
  replace hs := (List.pairwise_cons.mp hs).2
  have h3 := (List.pairwise_cons.mp hs).1 _ (List.Mem.head _)
  replace hs := (List.pairwise_cons.mp hs).2
  have h4 := (List.pairwise_cons.mp hs).1 _ (List.Mem.head _)
  replace hs := (List.pairwise_cons.mp hs).2
  have h5 := (List.pairwise_cons.mp hs).1 _ (List.Mem.head _)
  replace hs := (List.pairwise_cons.mp hs).2
  have h6 := (List.pairwise_cons.mp hs).1 _ (List.Mem.head _)
  replace hs := (List.pairwise_cons.mp hs).2
  have h7 := (List.pairwise_cons.mp hs).1 _ (List.Mem.head _)
  have hk := hm k (by simp)
  have hd : d = 85 := by omega
  have he : e = 85 := by omega
  have hf : f = 85 := by omega
  have hg : g = 85 := by omega
  have hh : k = 85 := by omega
  subst d; subst e; subst f; subst g; subst k
  by_cases ha : a = 88
  · left
    have hb : b = 85 := by omega
    have hc : c = 85 := by omega
    simp [A, ha, hb, hc]
  · by_cases ha' : a = 87
    · right; left
      have hb : b = 86 := by omega
      have hc : c = 85 := by omega
      simp [B, ha', hb, hc]
    · right; right
      have h₁ : a = 86 := by omega
      have h₂ : b = 86 := by omega
      have h₃ : c = 86 := by omega
      simp [C, h₁, h₂, h₃]

/-- Every counterexample to the proposed small-direction assertion has one of three profiles. -/
theorem profile_of_minimum (r : Rows) (g : CubeSubgraph r)
    (h683 : (edgeList r).length = 683)
    (hlarge : ¬ ∃ i : Fin 8, directionCount r i.val ≤ 84) :
    descending r = A ∨ descending r = B ∨ descending r = C := by
  let es := (edgeList r).map axis
  have h8 : ∀ i ∈ es, i < 8 := by
    intro i hi
    obtain ⟨⟨u,v⟩, he, rfl⟩ := List.mem_map.mp hi
    exact (axis_spec g he).1
  let order := fun a b : Nat => decide (a ≥ b)
  have perm := List.mergeSort_perm (tally es) order
  have sorted := List.sorted_mergeSort (le := order)
    (by intro a b c hab hbc; simp [order] at *; omega)
    (by intro a b; simp [order]; omega) (tally es)
  apply classify_counts
  · exact perm.length_eq
  · calc (descending r).sum = (tally es).sum := sum_perm perm
         _ = es.length := tally_sum es h8
         _ = 683 := by simpa [es] using h683
  · simpa [order, descending, es] using sorted
  · intro k hk
    have hm := perm.mem_iff.mp hk
    have each (i : Nat) (hi : i < 8) : 85 ≤ es.count i := by
      have hh : ¬ directionCount r i ≤ 84 := fun h => hlarge ⟨⟨i,hi⟩,h⟩
      change ¬ es.count i ≤ 84 at hh
      omega
    simp [tally] at hm
    rcases hm with h|h|h|h|h|h|h|h <;> subst k <;> apply each <;> decide

theorem counterexample_profile (r : Rows) (g : CubeSubgraph r) (_free : ¬ HasFourCycle r)
    (h683 : (edgeList r).length = 683)
    (hlarge : ¬ ∃ i : Fin 8, directionCount r i.val ≤ 84) :
    descending r = A ∨ descending r = B ∨ descending r = C :=
  profile_of_minimum r g h683 hlarge

#print axioms axis_spec
#print axioms classify_counts
#print axioms counterexample_profile

theorem count_mem_descending (r : Rows) (i : Fin 8) :
    directionCount r i.val ∈ descending r := by
  apply (List.mergeSort_perm _ _).mem_iff.mpr
  have hi := i.isLt
  have choices : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 ∨ i.val = 4 ∨
      i.val = 5 ∨ i.val = 6 ∨ i.val = 7 := by omega
  rcases choices with h|h|h|h|h|h|h|h <;> simp [directionCount, tally, h]

/-- Once the input graph has 683 edges, the conjectured small direction is
    equivalent to ruling out precisely the three displayed sorted profiles. -/
theorem small_iff_no_profiles (r : Rows) (g : CubeSubgraph r) (hf : ¬ HasFourCycle r)
    (ht : (edgeList r).length = 683) :
    (∃ i : Fin 8, directionCount r i.val ≤ 84) ↔
      ¬ (descending r = A ∨ descending r = B ∨ descending r = C) := by
  constructor
  · rintro ⟨i,hi⟩ (h|h|h)
    all_goals
      have hm := count_mem_descending r i
      rw [h] at hm
      simp [A,B,C] at hm
      omega
  · intro h
    exact Classical.byContradiction (fun hn => h (counterexample_profile r g hf ht hn))

#print axioms small_iff_no_profiles
end Q8Directions
