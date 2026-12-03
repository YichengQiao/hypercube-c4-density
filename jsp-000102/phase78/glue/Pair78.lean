import Parity78
namespace PairBase78
open Shared78 Core75 Fold75 Repair75 Bound75
set_option maxHeartbeats 900000
theorem ordered (n:Nat)(cut:ShrinkN n)(evenOff:NoEvenN n)
    (g r s:Graph)(sq:free g)(big:683≤edgeCount g)
    (i j:Axis)(ne:i≠j)(u:oddShores r i)(v:oddShores s j)
    (upper:distance g r+distance g s≤n)
    (ord:part (common i j) (diff g s) ≤ part (common i j) (diff g r)):
    ∃h,allOdd h ∧ distance g h+min 2 (part (common i j) (diff g r))≤distance g r+distance g s:=by
  let disc:=part (common i j) (diff r s)
  let dropped:=part (common i j) (diff g r)
  have t:=triangle r s g (common i j)
  have v₁:=leAll i j (diff g r)
  rw [distEq] at v₁
  have v₂:=leAll i j (diff g s)
  rw [distEq] at v₂
  have cap:disc≤n:=by unfold disc;omega
  have bigDrop:disc≤2*dropped:=by unfold dropped disc;omega
  obtain ⟨w,hw⟩:=discrepancy _ _ _ _ u v
  have c:disc=part (common i j) (slope w):=eqC _ _ _ _ hw
  obtain ⟨f,hf,smallCut⟩:=cut i j ne w (c ▸ cap)
  rw [←c] at smallCut
  have pot:potential i j (diff r s) f:=fun x hx a ha=>(hw _ hx _ ha).trans (hf _ hx _ ha)
  let h:=stitch r s j f
  have b:=cost g r s i j f
  change distance g h+dropped≤_ at b
  have sh:=shores r s i j f pot u v
  have D:distance g h+min 2 dropped≤distance g r+distance g s:=by omega
  rcases uniform h i j ne sh.1 sh.2 with yes|no
  · exact ⟨h,yes,D⟩
  · exact (evenOff g h i j ne sq big sh.1 (by omega) no).elim

def more (g r s:Graph)(i j:Axis):=
  max (part (common i j) (diff g r)) (part (common i j) (diff g s))
theorem paired (n:Nat)(cut:ShrinkN n)(evenOff:NoEvenN n)
    (g r s:Graph)(sq:free g)(big:683≤edgeCount g)
    (i j:Axis)(ne:i≠j)(u:oddShores r i)(v:oddShores s j)
    (upper:distance g r+distance g s≤n):
    ∃h,allOdd h ∧ distance g h+min 2 (more g r s i j)≤distance g r+distance g s:=by
  unfold more
  by_cases t:part (common i j) (diff g s)≤part (common i j) (diff g r)
  · rw [Nat.max_eq_left t]
    exact ordered n cut evenOff g r s sq big i j ne u v upper t
  · have z:part (common j i) (diff g r)≤part (common j i) (diff g s):=by rw [commC];omega
    obtain ⟨h,a,b⟩:=ordered n cut evenOff g s r sq big j i (Ne.symm ne) v u (by omega) z
    rw [commC] at b
    exact ⟨h,a,by omega⟩

theorem pair (n:Nat)(cut:ShrinkN n)(evenOff:NoEvenN n)
    (g r s:Graph)(sq:free g)(big:683≤edgeCount g)(tau:Nat)(prior:∀h,allOdd h → tau≤distance g h)
    (i j:Axis)(ne:i≠j)(u:oddShores r i)(v:oddShores s j):
    min (n+1) (tau+min 2 (minority g i j)) ≤ distance g r+distance g s:=by
  by_cases cap:distance g r+distance g s≤n
  · obtain ⟨h,ho,t⟩:=paired n cut evenOff g r s sq big i j ne u v cap
    have lower:=prior _ ho
    have p:=necessary g r i j ne u
    unfold more at t
    omega
  · omega

theorem equality (n:Nat)(cut:ShrinkN n)(evenOff:NoEvenN n)
    (g r s:Graph)(sq:free g)(big:683≤edgeCount g)(tau:Nat)(prior:∀h,allOdd h → tau≤distance g h)
    (i j:Axis)(ne:i≠j)(u:oddShores r i)(v:oddShores s j)
    (eq:distance g r+distance g s=tau)(bound:tau≤n):
    part (common i j) (diff g r)=0 ∧ part (common i j) (diff g s)=0 ∧
      ∃h,allOdd h ∧ distance g h=tau:=by
  obtain ⟨h,a,b⟩:=paired n cut evenOff g r s sq big i j ne u v (by omega)
  have p:=prior _ a
  unfold more at b
  exact ⟨by omega, by omega, h,a,by omega⟩

#print axioms paired
#print axioms pair
#print axioms equality
end PairBase78
