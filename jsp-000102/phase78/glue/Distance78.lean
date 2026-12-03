import Loss78
namespace Shared78
open Core75 Fold75 Bound75 Repair75
set_option maxRecDepth 5800
set_option maxHeartbeats 1100000

def Repair3 (g r:Graph)(i:Axis):=agrees g r i ∧ oddShores r i ∧ delta r g=3

theorem oriented (cut:Shrink)(evenOff:NoEven)(oddLimit:FullLimit)
    (g r s:Graph)(sq:free g)(big:683≤edgeCount g)
    (i j:Axis)(ne:i≠j)(u:Repair3 g r i)(v:Repair3 g s j)
    (ord:part (common i j) (diff g s) ≤ part (common i j) (diff g r)):
    ∃h,allOdd h ∧ distance g h≤12:=by
  have d₁:distance g r≤7:=by
    have t:=Five77.fourAdditions _ _ sq big i u.1 u.2.1 u.2.2
    unfold distance;rw [u.2.2];omega
  have d₂:distance g s≤7:=by
    have t:=Five77.fourAdditions _ _ sq big j v.1 v.2.1 v.2.2
    unfold distance;rw [v.2.2];omega
  let disc:=part (common i j) (diff r s)
  let dropped:=part (common i j) (diff g r)
  have t:=triangle r s g (common i j)
  have v₁:=leAll i j (diff g r)
  rw [distEq] at v₁
  have v₂:=leAll i j (diff g s)
  rw [distEq] at v₂
  have cap:disc≤14:=by unfold disc;omega
  have bigDrop:disc≤2*dropped:=by unfold dropped disc;omega
  obtain ⟨w,hw⟩:=discrepancy _ _ _ _ u.2.1 v.2.1
  have c:disc=part (common i j) (slope w):=eqC _ _ _ _ hw
  obtain ⟨f,hf,smallCut⟩:=cut i j ne w (c ▸ cap)
  rw [←c] at smallCut
  have pot:potential i j (diff r s) f:=fun x hx a ha=>(hw _ hx _ ha).trans (hf _ hx _ ha)
  let h:=stitch r s j f
  have b:=cost g r s i j f
  change distance g h+dropped≤_ at b
  have sh:=shores r s i j f pot u.2.1 v.2.1
  have little:volume f=0 ∨ volume f+2≤dropped:=by
    unfold Glue77.profile at smallCut
    repeat' first | omega | split at smallCut
  have D:distance g h≤14:=by omega
  have hO:allOdd h:=by
    rcases uniform h i j ne sh.1 sh.2 with yes|no
    · exact yes
    · exact (evenOff g r h i j ne sq big u.2.1 u.2.2 (by omega) no).elim
  refine ⟨h,hO,?_⟩
  rcases little with zero|pos
  · have R:=outCost g r s i j f
    change delta h g≤_ at R
    rw [u.2.2,v.2.2,zero] at R
    have lim:=oddLimit _ hO
    have e:=difference g h
    unfold distance;omega
  · omega

theorem glued (cut:Shrink)(evenOff:NoEven)(oddLimit:FullLimit)
    (g r s:Graph)(sq:free g)(big:683≤edgeCount g)
    (i j:Axis)(ne:i≠j)(u:Repair3 g r i)(v:Repair3 g s j):
    ∃h,allOdd h ∧ distance g h≤12:=by
  by_cases t:part (common i j) (diff g s)≤part (common i j) (diff g r)
  · exact oriented cut evenOff oddLimit g r s sq big i j ne u v t
  · apply oriented cut evenOff oddLimit g s r sq big j i (Ne.symm ne) v u
    rw [commC];omega

theorem uniqueAxis (cut:Shrink)(evenOff:NoEven)(oddLimit:FullLimit)
    (g r s:Graph)(sq:free g)(big:683≤edgeCount g)
    (prior:∀h,allOdd h → 13≤distance g h)
    (i j:Axis)(u:Repair3 g r i)(v:Repair3 g s j):i=j:=by
  by_cases ne:i=j
  · exact ne
  obtain ⟨h,ho,d⟩:=glued cut evenOff oddLimit g r s sq big i j ne u v
  have t:=prior _ ho
  omega
#print axioms glued
#print axioms uniqueAxis
end Shared78
