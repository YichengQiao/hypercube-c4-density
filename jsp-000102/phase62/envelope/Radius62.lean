import Support62
import Shadow62
import Chart61
namespace Radius62
open Incidence61 Partition61 Envelope62
abbrev Graph := Capacity61.Graph

/-- The sole eight-cube assumptions concern physical edges and faces. Every
downward superset of the missing positions has at least two extra positions
on any rich axis with 86 or more edges, and at least three on an 88-axis. -/
theorem normalized (g : Graph) (D : V→Bool) (cov : Covers g D) (down : MonoRank61.Downset D)
    (hg : edges g=683) (rich : Monotone61.Rich g) (sq : Capacity61.NoQ8Square g)
    (c6 : Monotone61.Caps6 g) (c5 : Monotone61.Caps5 g) :
    (86≤dir g 7 → 2≤MonoRank61.size (extra g D)) ∧
    (88≤dir g 7 → 3≤MonoRank61.size (extra g D)) := by
  have lo := Support62.low g D cov down sq c6 (Support62.richFloor g hg rich)
  have sz := Support62.sizes g D cov
  have price := physical_price g D cov down sq c6 c5
  have bill := Support62.bill21 (extra g D)
  constructor
  · intro heavy
    apply Classical.byContradiction
    intro no
    have q := Shadow62.bound43 D down lo (by omega)
    omega
  · intro heavy
    apply Classical.byContradiction
    intro no
    have q := Shadow62.bound42 D down lo (by omega)
    omega

/-- A signed chart lists the 128 crossing positions after a specified choice
of physical crossing direction and independent coordinate complements. -/
theorem every_chart (g : Graph) (axis : Fin 8) (signs : Chart61.Vertex)
    (D : V→Bool) (cov : Covers (Chart61.rechart axis signs g) D) (down : MonoRank61.Downset D)
    (hg : edges g=683) (rich : Monotone61.Rich g) (sq : Capacity61.NoQ8Square g)
    (caps : ∀f : Graph, Capacity61.NoQ8Square f → Monotone61.Caps6 f ∧ Monotone61.Caps5 f) :
    (86≤dir g axis.val → 2≤MonoRank61.size (extra (Chart61.rechart axis signs g) D)) ∧
    (88≤dir g axis.val → 3≤MonoRank61.size (extra (Chart61.rechart axis signs g) D)) := by
  let f := Chart61.rechart axis signs g
  have s := (Chart61.rechart_square axis signs g).2 sq
  have c := caps f s
  have hi : Monotone61.Rich f := by
    intro k
    have e := Chart61.rechart_dir axis signs g (Chart61.swap axis k)
    rw [Chart61.swap_twice] at e
    change 85≤dir (Chart61.rechart axis signs g) k.val
    rw [e]
    exact rich (Chart61.swap axis k)
  have res := normalized f D cov down ((Chart61.rechart_edges ..).trans hg) hi s c.1 c.2
  have e := Chart61.rechart_dir axis signs g axis
  have flip : Chart61.swap axis axis=7 := by simp [Chart61.swap]
  rw [flip] at e
  change dir (Chart61.rechart axis signs g) 7=dir g axis.val at e
  dsimp [f] at res
  rw [e] at res
  exact res

#print axioms every_chart
end Radius62
