import Tournament92
import Price92
import Square92

namespace Three92
open Core75 Sites75 Repair75 Sectors76 Field76
set_option maxHeartbeats 800000
set_option maxRecDepth 6000

private theorem third (f : Axis → Nat) (u : 5 ≤ total axes f)
    (cap : ∀ i, f i ≤ 2) (a b : Axis) :
    ∃ c, c ≠ a ∧ c ≠ b ∧ 0 < f c := by
  apply Classical.byContradiction
  intro noth
  have bound : total axes f ≤ total axes
      (fun c => (if c = a then 2 else 0) + (if c = b then 2 else 0)) := by
    apply totalLe
    intro c _
    have v := cap c
    by_cases p : c = a
    · rw [if_pos p]; omega
    by_cases q : c = b
    · rw [if_pos q]; omega
    have z : ¬0 < f c := fun h => noth ⟨c,p,q,h⟩
    omega
  rw [add, pick axes nodup a (fun _ => 2), pick axes nodup b (fun _ => 2),
      if_pos (member a), if_pos (member b)] at bound
  omega

private theorem cover (f : Nat → Nat) (y : Nat) (hy : y ∈ V)
    (sameSum : total V f ≤ total axes (fun i => f (step y i)))
    (z : Nat) (hz : z ∈ V) (pos : 0 < f z) :
    ∃ i : Axis, z = step y i := by
  apply Classical.byContradiction
  intro n
  let cut := fun t => if t = z then 0 else f t
  have e : total axes (fun i => cut (step y i)) = total axes (fun i => f (step y i)) := by
    apply totalCong
    intro i _
    have p : step y i ≠ z := fun t => n ⟨i,t.symm⟩
    simp [cut,p]
  have v := gather cut y hy
  rw [e] at v
  have a : total V (fun t => cut t + (if t = z then f t else 0)) = total V f := by
    apply totalCong
    intro t _
    by_cases w : t = z <;> simp [cut,w]
  rw [add,pick V List.nodup_range,if_pos hz] at a
  omega

/-- Two saturating same-parity sites would have three common cube neighbours. -/
theorem impossible (g r : Graph) (k : Axis) (size : edgeCount (extras r g) = 5)
    (cap : ∀ x ∈ V, deg (extras r g) x ≤ 2) {x y : Nat}
    (hx : x ∈ V) (hy : y ∈ V) (ne : x ≠ y) (par : label x = label y)
    (u : 5 ≤ Tournament92.localCost g r k x)
    (v : 5 ≤ Tournament92.localCost g r k y) : False := by
  let M := extras r g
  let f := fun z => if label z = (!label x) then deg M z else 0
  have sum : total V f = 5 := (Price92.oneSide M (!label x)).trans size
  have see (z : Nat) (h : label z = label x)
      (w : 5 ≤ Tournament92.localCost g r k z) :
      5 ≤ total axes (fun i => f (step z i)) := by
    have sl : (Tournament92.absent r k z).Sublist axes :=
      List.Sublist.trans List.filter_sublist List.filter_sublist
    have l := sublist (fun i => f (step z i)) sl
    have e : total (Tournament92.absent r k z) (fun i => f (step z i)) =
        Tournament92.localCost g r k z := by
      apply totalCong
      intro i _
      simp [f,other,h,M]
    rw [e] at l
    exact Nat.le_trans w l
  have mx := see x rfl u
  have my := see y par.symm v
  have bnd (i : Axis) : f (step x i) ≤ 2 := by
    simpa [f,other,M] using cap _ (small x i hx)
  let h := third (fun i => f (step x i)) mx bnd
  obtain ⟨a,_,_,pa⟩ := h 0 0
  obtain ⟨b,ba,_,pb⟩ := h a a
  obtain ⟨c,ca,cb,pc⟩ := h a b
  have find (i : Axis) (p : 0 < f (step x i)) : ∃j, step x i = step y j :=
    cover f y hy (by omega) (step x i) (small x i hx) p
  obtain ⟨i,hi⟩ := find a pa
  obtain ⟨j,hj⟩ := find b pb
  obtain ⟨l,hl⟩ := find c pc
  exact Square92.three ne (Ne.symm ba) (Ne.symm ca) (Ne.symm cb) hi hj hl

#print axioms impossible
end Three92
