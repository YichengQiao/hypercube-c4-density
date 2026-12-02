import Partition61
import PhysicalPrice61

namespace Monotone61
open Partition61 Incidence61
abbrev Graph := Capacity61.Graph

/-- Bounds for the indicated physical five- and six-dimensional faces. -/
def Caps6 (g : Graph) := ∀i j : Ax, i≠j → ∀a b, cell g i j a b≤132
def Caps5 (g : Graph) := ∀i j : Ax, i≠j → ∀t, Capacity61.layer g i j false t≤56
def Rich (g : Graph) := ∀k : Fin 8,85≤dir g k.val

private theorem directionSum (g : Graph) : edges g=dir g 0+dir g 1+dir g 2+
    dir g 3+dir g 4+dir g 5+dir g 6+dir g 7 := by
  have a := byDirection g
  change edges g=(dir g 0+(dir g 1+(dir g 2+(dir g 3+(dir g 4+(dir g 5+(dir g 6+0)))))))+dir g 7 at a
  omega

private theorem pairBudget (g : Graph) (hg : edges g=683) (lo : Rich g) :
    dir g 7≤88 ∧ ∀p∈pairs,dir g p.1.val+dir g p.2.val≤173 := by
  have s := directionSum g
  have l0 := lo (0 : Fin 8)
  change 85 ≤ dir g 0 at l0
  have l1 := lo (1 : Fin 8)
  change 85 ≤ dir g 1 at l1
  have l2 := lo (2 : Fin 8)
  change 85 ≤ dir g 2 at l2
  have l3 := lo (3 : Fin 8)
  change 85 ≤ dir g 3 at l3
  have l4 := lo (4 : Fin 8)
  change 85 ≤ dir g 4 at l4
  have l5 := lo (5 : Fin 8)
  change 85 ≤ dir g 5 at l5
  have l6 := lo (6 : Fin 8)
  change 85 ≤ dir g 6 at l6
  have l7 := lo (7 : Fin 8)
  change 85 ≤ dir g 7 at l7
  constructor
  · omega
  intro p hp
  simp only [pairs,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  all_goals subst p
  · change dir g 0 + dir g 1 ≤ 173
    omega
  · change dir g 0 + dir g 2 ≤ 173
    omega
  · change dir g 0 + dir g 3 ≤ 173
    omega
  · change dir g 0 + dir g 4 ≤ 173
    omega
  · change dir g 0 + dir g 5 ≤ 173
    omega
  · change dir g 0 + dir g 6 ≤ 173
    omega
  · change dir g 1 + dir g 2 ≤ 173
    omega
  · change dir g 1 + dir g 3 ≤ 173
    omega
  · change dir g 1 + dir g 4 ≤ 173
    omega
  · change dir g 1 + dir g 5 ≤ 173
    omega
  · change dir g 1 + dir g 6 ≤ 173
    omega
  · change dir g 2 + dir g 3 ≤ 173
    omega
  · change dir g 2 + dir g 4 ≤ 173
    omega
  · change dir g 2 + dir g 5 ≤ 173
    omega
  · change dir g 2 + dir g 6 ≤ 173
    omega
  · change dir g 3 + dir g 4 ≤ 173
    omega
  · change dir g 3 + dir g 5 ≤ 173
    omega
  · change dir g 3 + dir g 6 ≤ 173
    omega
  · change dir g 4 + dir g 5 ≤ 173
    omega
  · change dir g 4 + dir g 6 ≤ 173
    omega
  · change dir g 5 + dir g 6 ≤ 173
    omega

private theorem differ : ∀p∈pairs,p.1≠p.2 := by decide +kernel

/-- No standard coordinate downset can be the vertical missing-edge mask in a rich
683-edge square-free eight-cube. The small cube extremal bounds are explicit premises. -/
theorem no_downset (g : Graph) (hg : edges g=683) (lo : Rich g)
    (sq : Capacity61.NoQ8Square g) (c6 : Caps6 g) (c5 : Caps5 g) :
    ¬MonoRank61.Downset (PhysicalPrice61.missing g) := by
  intro down
  let M := PhysicalPrice61.missing g
  let d := fun i : Ax => (dir g i.val : Int)
  have s := directionSum g
  have hh := lo (7 : Fin 8)
  change 85≤dir g 7 at hh
  obtain ⟨hhMax,small⟩ := pairBudget g hg lo
  have vert := verticalHoles g
  have count := PhysicalPrice61.size_eq g
  have slots := PhysicalPrice61.down_slots g down
  have hits : ∀p∈pairs,∃v : V,inCell v p true=true ∧ M v=true := by
    intro p hp
    have ne := differ p hp
    have part := partition g p.1 p.2 ne
    have a := c6 p.1 p.2 ne false false
    have b := c6 p.1 p.2 ne false true
    have c := c6 p.1 p.2 ne true false
    have t := Capacity61.cell11_global g p.1 p.2 ne sq slots
    have e := diag g p.1 p.2 true
    have sm := small p hp
    apply PhysicalPrice61.hit_of_pos
    omega
  have low := low_filled M (fun x y h k => down x y k h) hits
  have r := MonoRank61.bound M (MonoRank61.size M) down low rfl
    (by dsimp [M];omega) (by dsimp [M];omega)
  have dirEq : total axes d+(dir g 7 : Int)=683 := by
    change (dir g 0 : Int)+((dir g 1 : Int)+((dir g 2 : Int)+((dir g 3 : Int)+((dir g 4 : Int)+((dir g 5 : Int)+((dir g 6 : Int)+0))))))+(dir g 7 : Int)=683
    omega
  have cut : ∀p∈pairs,(683-d p.1-d p.2)+faceCost M p≤520 := by
    intro p hp
    have ne := differ p hp
    have part := partition g p.1 p.2 ne
    have b := c6 p.1 p.2 ne false true
    have c := c6 p.1 p.2 ne true false
    have t := Capacity61.cell11_global g p.1 p.2 ne sq slots
    have f := Capacity61.cell00 g p.1 p.2 ne (c5 _ _ ne false) (c5 _ _ ne true)
    have et := diag g p.1 p.2 true
    have ef := diag g p.1 p.2 false
    dsimp [d,M]
    rw [PhysicalPrice61.faceCost_eq]
    omega
  have z := normalized_bound M 683 (dir g 7) d dirEq cut
  rw [PhysicalPrice61.score_eq] at z
  dsimp [M] at r z
  omega

#print axioms no_downset
end Monotone61

