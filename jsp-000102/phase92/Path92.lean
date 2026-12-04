import Tournament92

namespace Path92
open Core75 Fold75 Degree75 Bound75 Repair75 Sites75 Matching91 Field76 Tournament92
set_option maxRecDepth 6500
set_option maxHeartbeats 1800000

/-- At a joined vertex, every incident deletion either pays waste or points
    to a crossing hole in one of the absent horizontal directions. -/
theorem joined (g r : Graph) (k : Axis) (keep : agrees g r k)
    (x : Nat) (hx : x ∈ V) (a : on r x k = true) :
    deg (extras r g) x ≤ holes r k x + Budget76.waste g r k := by
  let M := extras r g
  let f := Budget76.yes r k M
  have budget : total axes (fun i => f (Edge76.slot x i)) ≤ Budget76.waste g r k := by
    have h : total axes (fun i => f (Edge76.slot x i)) ≤ Edge76.sum f := by
      apply totalLe
      intro i _
      have h := Edge76.good x i hx
      change (Edge76.slot x i).2 ∈ Edge76.lower i at h
      exact one (Edge76.lower i) (List.nodup_range.filter _) (Edge76.slot x i).2 h
        (fun y => f (i,y))
    unfold Budget76.waste
    exact Nat.le_trans h (Nat.le_add_left _ _)
  have z : on M x k = false := by simp [M,Budget76.extra,keep x hx]
  have d := HV (on M) k x
  rw [z,Bool.toNat_false,Nat.add_zero] at d
  change degH (on M) k x = deg M x at d
  have u : degH (on M) k x ≤ holes r k x + total (H k) (fun i => f (Edge76.slot x i)) := by
    unfold degH holes absent
    rw [filtered, ←add]
    apply totalLe
    intro i _
    cases b : on M x i
    · simp [b]
    have nr : on r x i = false := by
      unfold M at b
      cases h : on r x i <;> simp_all [Budget76.extra]
    cases c : on r (step x i) k <;> simp [f,Budget76.yes,Budget76.tt,Edge76.get,a,b,c,nr]
  have v : total (H k) (fun i => f (Edge76.slot x i)) ≤
      total axes (fun i => f (Edge76.slot x i)) := sublist _ List.filter_sublist
  change deg M x ≤ _
  omega

theorem price (g r : Graph) (ok : free g) (k : Axis) (keep : agrees g r k)
    (odd : oddShores r k) (sub : subgraph r g) (qg : Q (on g) = 0)
    (qf : Q (fold (on r) k) ≤ 2) (w : Budget76.waste g r k ≤ 1)
    (x : Nat) (hx : x ∈ V) (d : deg (extras r g) x = 2) (g5 : deg g x = 5) :
    5 ≤ Tournament92.localCost g r k x := by
  have s := Tournament92.splitD g r sub x hx
  have hv := HV (on r) k x
  change _ = deg r x at hv
  have n := width r k x
  have t := Tournament92.bound g r ok k keep odd sub x hx
  dsimp only at t
  have p := (lower g r k sub x hx).1
  cases a : on r x k
  · rw [a,Bool.toNat_false] at hv
    have sz : (absent r k x).length = 4 := by omega
    have h : degH (on r) k x = 3 := by omega
    rw [sz,h,d] at t
    have cost := one V List.nodup_range x hx (fun y => charge (atV (fold (on r) k) y))
    change charge (atV (fold (on r) k) x) ≤ Q (fold (on r) k) at cost
    have lo : ∀ f : Fin 4, 3 ≤ charge f.val := by decide +kernel
    have high : 4 ≤ atV (fold (on r) k) x := by
      by_cases v : atV (fold (on r) k) x < 4
      · have q : 3 ≤ charge (atV (fold (on r) k) x) := lo ⟨_,v⟩
        omega
      · omega
    have j := unjoined r k x a
    omega
  · rw [a,Bool.toNat_true] at hv
    have sz : (absent r k x).length = 5 := by omega
    have h : degH (on r) k x = 2 := by omega
    rw [sz,h,d] at t
    have j := Path92.joined g r k keep x hx a
    omega

#print axioms joined
#print axioms price
end Path92
