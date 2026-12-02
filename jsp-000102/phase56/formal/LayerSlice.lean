import DirectionProfile
import Thinning

namespace Q8Slices
open Q8Certificate Q8Directions

/-- Horizontal edges are assigned by the bit at their first endpoint. -/
def facetCount (r : Rows) (i : Fin 8) (b : Bool) : Nat :=
  ((edgeList r).filter fun e => decide (axis e ≠ i.val) && (e.1.val.testBit i.val == b)).length

theorem horizontal_same_bit {r : Rows} (g : CubeSubgraph r) {u v : Vertex}
    (he : (u,v) ∈ edgeList r) (i : Fin 8) (ha : axis (u,v) ≠ i.val) :
    u.val.testBit i.val = v.val.testBit i.val := by
  have hb := congrArg (fun n : Nat => n.testBit i.val) (axis_spec g he).2
  simp [Nat.testBit_xor, Nat.testBit_two_pow, ha] at hb
  cases h : u.val.testBit i.val <;> cases k : v.val.testBit i.val <;> simp_all

private theorem split (es : List Edge) (i : Fin 8) :
    (es.map axis).count i.val +
      (es.filter (fun e => decide (axis e ≠ i.val) && (e.1.val.testBit i.val == false))).length +
      (es.filter (fun e => decide (axis e ≠ i.val) && (e.1.val.testBit i.val == true))).length =
      es.length := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    by_cases h : axis e = i.val <;> cases hbit : e.1.val.testBit i.val <;>
      simp_all [List.count_cons, List.filter_cons] <;> omega

theorem horizontal_total_598 (r : Rows) (i : Fin 8) (h : (edgeList r).length = 683)
    (hc : directionCount r i.val = 85) : facetCount r i false + facetCount r i true = 598 := by
  have t := split (edgeList r) i
  change directionCount r i.val + facetCount r i false + facetCount r i true = (edgeList r).length at t
  omega

abbrev Pos := Fin 128
def low (x : Pos) : Vertex := ⟨x.val, by have := x.isLt; omega⟩
def high (x : Pos) : Vertex := ⟨x.val + 128, by have := x.isLt; omega⟩
def vertical (r : Rows) (x : Pos) : Bool := decide (high x ∈ r (low x))

def common (r : Rows) (x y : Pos) : Prop :=
  Adj r (low x) (low y) ∧ Adj r (high x) (high y)

theorem no_adjacent_verticals {r : Rows} (g : CubeSubgraph r) (hf : ¬ HasFourCycle r)
    {x y : Pos} (hxy : common r x y) : ¬ (vertical r x = true ∧ vertical r y = true) := by
  rintro ⟨hx,hy⟩
  have hxl : high x ∈ r (low x) := of_decide_eq_true hx
  have hyl : high y ∈ r (low y) := of_decide_eq_true hy
  apply hf
  refine ⟨low x,low y,high y,high x,?_,?_,hxy.1,hyl,g.symmetric _ _ hxy.2,g.symmetric _ _ hxl⟩
  all_goals
    intro h
    have eqn := congrArg Fin.val h
    simp [low,high] at eqn
    have := x.isLt
    have := y.isLt
    omega

theorem nodup_length_le {α : Type} [DecidableEq α] (xs ys : List α)
    (hn : xs.Nodup) (hs : xs ⊆ ys) : xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp hn
    have hx : x ∈ ys := hs (by simp)
    have ht : xs ⊆ ys.erase x := by
      intro a ha
      have ne : a ≠ x := fun he => fresh (he ▸ ha)
      exact (List.mem_erase_of_ne ne).mpr (hs (by simp [ha]))
    have hb := ih (ys.erase x) tail ht
    rw [List.length_erase, if_pos hx] at hb
    have := List.length_pos_of_mem hx
    simp only [List.length_cons]
    omega

private theorem partition_size {α : Type} (f : α → Bool) (xs : List α) :
    (xs.filter f).length + (xs.filter fun x => !(f x)).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases h : f x <;> simp [List.filter_cons,h] <;> omega

/-- A certificate can give one distinct absent vertical position for each matched edge.
    Its length together with all selected verticals is bounded by 128. -/
theorem matching_bound (r : Rows) (g : CubeSubgraph r) (hf : ¬ HasFourCycle r)
    (pairs : List (Pos × Pos)) (hc : ∀ p ∈ pairs, common r p.1 p.2)
    (distinct : (pairs.flatMap (fun p => [p.1,p.2])).Nodup) :
    ((List.finRange 128).filter (vertical r)).length + pairs.length ≤ 128 := by
  let absent (p : Pos × Pos) := if vertical r p.1 then p.2 else p.1
  have endpoint (p : Pos × Pos) : absent p = p.1 ∨ absent p = p.2 := by
    cases h : vertical r p.1 <;> simp [absent,h]
  have sub (ls : List (Pos × Pos)) :
      (ls.map absent).Sublist (ls.flatMap fun p => [p.1,p.2]) := by
    induction ls with
    | nil => exact .slnil
    | cons p ls ih =>
      change (absent p :: ls.map absent).Sublist (p.1 :: p.2 :: _)
      rcases endpoint p with h|h
      · rw [h]; exact (ih.cons p.2).cons₂ p.1
      · rw [h]; exact (ih.cons₂ p.2).cons p.1
  have hs : pairs.map absent ⊆ (List.finRange 128).filter (fun x => !(vertical r x)) := by
    intro x hx
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hx
    apply List.mem_filter.mpr
    refine ⟨List.mem_ofFn.mpr ⟨_,rfl⟩,?_⟩
    have h := no_adjacent_verticals g hf (hc p hp)
    cases h₁ : vertical r p.1 <;> cases h₂ : vertical r p.2 <;> simp_all [absent]
  have hb := nodup_length_le _ _ (distinct.sublist (sub pairs)) hs
  simp only [List.length_map] at hb
  have ht := partition_size (vertical r) (List.finRange 128)
  rw [List.length_finRange] at ht
  omega

#print axioms horizontal_same_bit
#print axioms horizontal_total_598
#print axioms no_adjacent_verticals
#print axioms matching_bound

/-- Every selected edge in direction seven occurs among the selected low-to-high pairs. -/
theorem axis_seven_le_verticals (r : Rows) (g : CubeSubgraph r) :
    directionCount r 7 ≤ ((List.finRange 128).filter (vertical r)).length := by
  let cross := (edgeList r).filter fun e => axis e == 7
  let vs := (List.finRange 128).filter (vertical r)
  have hlen : directionCount r 7 = cross.length := by
    unfold directionCount cross
    rw [List.count_eq_countP, List.countP_eq_length_filter, List.filter_map, List.length_map]
    rfl
  have bits : ∀ u : Vertex, u.val < (u.val ^^^ 128) →
      u.val < 128 ∧ u.val ^^^ 128 = u.val + 128 := by decide +kernel
  have hs : cross ⊆ vs.map (fun x => (low x,high x)) := by
    intro ⟨u,v⟩ he
    obtain ⟨he,h7⟩ := List.mem_filter.mp he
    have h7' : axis (u,v) = 7 := beq_iff_eq.mp h7
    have hv := (axis_spec g he).2
    rw [h7'] at hv
    change u.val ^^^ v.val = 128 at hv
    have eqn : v.val = u.val ^^^ 128 := by
      rw [← hv, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
    obtain ⟨hl,ha⟩ := (mem_edgeList r u v).mp he
    have lt : u.val < (u.val ^^^ 128) := eqn ▸ hl
    obtain ⟨bound,form⟩ := bits u lt
    let x : Pos := ⟨u.val,bound⟩
    have hlow : low x = u := Fin.ext rfl
    have hhigh : high x = v := Fin.ext (eqn.trans form).symm
    apply List.mem_map.mpr
    refine ⟨x,List.mem_filter.mpr ⟨List.mem_ofFn.mpr ⟨_,rfl⟩,?_⟩,?_⟩
    · simpa [vertical,hlow,hhigh,Adj] using ha
    · exact Prod.ext hlow hhigh
  have hbound := nodup_length_le cross _ ((edgeList_distinct r g).sublist List.filter_sublist) hs
  simpa [hlen,vs] using hbound
#print axioms axis_seven_le_verticals
end Q8Slices
