import Pair78
namespace PairBase78
open Core75 Shared78 Fold75 Bound75
set_option maxHeartbeats 850000
theorem length (i j:Axis)(ne:i≠j):(common i j).length=6:=by
  have h:∀i j:Axis,i≠j → (common i j).length=6:=by decide +kernel
  exact h i j ne

theorem paritySplit (g:Graph)(i j:Axis)(ne:i≠j):
    polarity g i j 0+polarity g i j 1=6:=by
  unfold polarity;rw [←add]
  have t(a:Axis):(if col g a%2=0 then 1 else 0)+(if col g a%2=1 then 1 else 0)=1:=by
    split <;>split <;>omega
  rw [totalCong _ _ _ (fun a _=>t a),const,length _ _ ne]

def isA (g:Graph)(k:Axis):=col g k=88 ∧ ∀a,a≠k→col g a=85

theorem aLight (g:Graph)(k i j:Axis)(A:isA g k)(ne:i≠j)(ik:i≠k)(jk:j≠k):
    minority g i j=1:=by
  have v(a:Axis):(if col g a%2=0 then 1 else 0)=(if a=k then 1 else 0):=by
    by_cases h:a=k
    · subst a;simp [A.1]
    · simp [h,A.2 a h]
  have p:polarity g i j 0=1:=by
    unfold polarity
    rw [totalCong _ _ _ (fun a _=>v a),pick (common i j) (List.filter_sublist.nodup Sites75.nodup) k (fun _=>1)]
    rw [if_pos ((memCommon _ _ _).mpr ⟨Ne.symm ik,Ne.symm jk⟩)]
  have t:=paritySplit g i j ne
  unfold minority;omega

theorem light (n:Nat)(cut:ShrinkN n)(evenOff:NoEvenN n)(lower:15≤n)
    (g r s:Graph)(sq:free g)(big:683≤edgeCount g)(prior:∀h,allOdd h → 15≤distance g h)
    (k i j:Axis)(A:isA g k)(ne:i≠j)(ik:i≠k)(jk:j≠k)(u:oddShores r i)(v:oddShores s j):
    16 ≤ distance g r+distance g s:=by
  have h:=pair n cut evenOff g r s sq big 15 prior i j ne u v
  rw [aLight g k i j A ne ik jk] at h
  omega
#print axioms light
end PairBase78
