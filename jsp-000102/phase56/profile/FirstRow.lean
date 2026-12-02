import PlaneParity
import Physical

namespace Q8ProfileCertificate
open Q8PlaneParity

/-- Each family records the parity flags on its 64 physical coordinate squares. -/
def targetBoard (g : Graph) := axPairs.map fun p =>
  (bases p.1 p.2).map fun x => !(faceBit g (boundary p.1 p.2 x))
def repairBoard (r : Graph) := axPairs.map fun p =>
  (bases p.1 p.2).map fun x => faceBit r (boundary p.1 p.2 x)

/-- Enlarged type equivalence. It permits independently permuting the 64 squares
    in each direction pair, and arbitrarily permuting the 28 families. -/
def FamilyMatch (r g : Graph) :=
  ((targetBoard g).map fun l => (l.filter id).length).Perm
  ((repairBoard r).map fun l => (l.filter id).length)

private def oddRows (ls : List (List Bool)) := (ls.filter fun l => par l id).length
private theorem par_map {α : Type} (l : List α) (f : α → Bool) :
    par (l.map f) id = par l f := by induction l with | nil => rfl | cons a t ih => simp [par,ih]
private def oddNat : Nat → Bool | 0 => false | n+1 => !(oddNat n)
private theorem par_count (l : List Bool) : par l id = oddNat (l.filter id).length := by
  induction l with | nil => rfl | cons a l ih => cases a <;> simp [par,ih,List.filter_cons,oddNat]
private theorem odd_rows_perm {ls rs : List (List Bool)}
    (h : (ls.map fun l => (l.filter id).length).Perm (rs.map fun l => (l.filter id).length)) :
    oddRows ls = oddRows rs := by
  have eqn (xs : List (List Bool)) : oddRows xs =
      (((xs.map fun l => (l.filter id).length).filter oddNat).length) := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      unfold oddRows at *
      simp only [List.map_cons,List.filter_cons,par_count] at *
      split <;> simp_all
  rw [eqn,eqn]; exact (h.filter oddNat).length_eq

private theorem odd_target (g : Graph) : oddRows (targetBoard g) = oddPlanes g := by
  unfold oddRows targetBoard oddPlanes
  rw [List.filter_map,List.length_map]
  apply congrArg List.length; apply List.filter_congr
  intro p _; exact par_map _ _
private theorem nonDiagonal {p : Ax × Ax} (hp : p∈axPairs) : p.1 ≠ p.2 := by
  obtain ⟨i,_,hm⟩ := List.mem_flatMap.mp hp
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hm
  exact Fin.ne_of_lt (of_decide_eq_true (List.mem_filter.mp hj).2)
private theorem odd_repair (r : Graph) : oddRows (repairBoard r) = crossings (col r) := by
  unfold oddRows repairBoard crossings
  rw [List.filter_map,List.length_map]; apply congrArg List.length; apply List.filter_congr
  intro p hp
  simp only [Function.comp_apply,par_map]
  exact raw_plane r _ _ (nonDiagonal hp)

theorem no_A_from_repair (r g : Graph) (h : represents r g) (hc : crossings (col r) ≠ 7) : ¬ isA g := by
  intro ha; exact hc ((plane_count_from_colors r g h).symm.trans (seven_odd_planes g ha))

theorem no_A_from_families (r g : Graph) (h : FamilyMatch r g)
    (hc : crossings (col r) ≠ 7) : ¬ isA g := by
  intro ha
  have hh := odd_rows_perm h
  rw [odd_target,odd_repair,seven_odd_planes g ha] at hh
  exact hc hh.symm

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem row353_fifteen : crossings (col Row353.switched) = 15 := by decide +kernel

theorem row353_no_A (g : Graph) (h : FamilyMatch Row353.switched g) : ¬ isA g :=
  no_A_from_families _ _ h (by rw [row353_fifteen]; decide)

#print axioms no_A_from_families
#print axioms row353_fifteen
#print axioms row353_no_A
end Q8ProfileCertificate
