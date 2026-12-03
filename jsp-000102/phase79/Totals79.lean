import Sum79
namespace Totals79
open Core75 Bound75 Shared78 Empty79 Sum79
set_option maxHeartbeats 800000
theorem groups (w:Axis→Nat)(p:Nat)(lo:∀i j k:Axis,i≠j→i≠k→j≠k→p≤w i+w j+w k):
    p+5*((p+2)/3)≤total axes w:=by
  let n:=(p+2)/3
  have pickTwo:∃i j:Axis,i≠j∧∀a,a≠i→a≠j→n≤w a:=by
    by_cases a:∃i:Axis,w i<n
    · obtain ⟨i,hi⟩:=a
      by_cases b:∃j:Axis,i≠j∧w j<n
      · obtain ⟨j,hj,z⟩:=b
        exact ⟨i,j,hj,fun a h0 h1=>by
          have x:=lo i j a hj (Ne.symm h0) (Ne.symm h1)
          unfold n at *;omega⟩
      obtain ⟨j,hj,_⟩:=outside4 i i i i
      exact ⟨i,j,Ne.symm hj,fun a h0 _=>Nat.le_of_not_gt (fun v=>b ⟨a,Ne.symm h0,v⟩)⟩
    exact ⟨0,1,by decide,fun x _ _=>Nat.le_of_not_gt (fun v=>a ⟨x,v⟩)⟩
  obtain ⟨i,j,ij,okay⟩:=pickTwo
  obtain ⟨k,ki,kj,_⟩:=outside4 i j i j
  have v:=lo _ _ _ ij (Ne.symm ki) (Ne.symm kj)
  have t:=collect _ _ _ ij (Ne.symm ki) (Ne.symm kj) w n (fun a h0 h1 _=>okay a h0 h1)
  unfold n at t;omega
def someTie (g:Graph)(R:Axis→Graph):=∃i j k:Axis,i≠j∧i≠k∧j≠k∧ties g R i j k
theorem without (g:Graph)(R:Axis→Graph)(q:repairs g R)(prior:low g)(no:¬someTie g R):
    86≤total axes (d g R):=by
  refine groups (d g R) 31 ?_
  intro i j k ij ik jk
  have v:=Sum79.thirty _ _ q prior _ _ _ ij ik jk
  have t:¬ties g R i j k:=fun h=>no ⟨i,j,k,ij,ik,jk,h⟩
  unfold ties at t;omega
theorem generic (g:Graph)(R:Axis→Graph)(q:repairs g R)(prior:low g)(ext:excluded g R):
    85≤total axes (d g R):=by
  by_cases h:someTie g R
  · obtain ⟨i,j,k,ij,ik,jk,t⟩:=h
    exact anyTie _ _ q prior ext _ _ _ ij ik jk t 10 (by decide) (by unfold ties at t;omega)
  have b:=without _ _ q prior h;omega
theorem evenOne (g:Graph)(R:Axis→Graph)(q:repairs g R)(prior:low g)(ext:excluded g R)
    (h:Axis)(profile:oneEven g h):86≤total axes (d g R) ∧ (someTie g R→90≤total axes (d g R)):=by
  have z(v:someTie g R):90≤total axes (d g R):=by
    obtain ⟨i,j,k,ij,ik,jk,t⟩:=v
    exact ninety _ _ q prior ext _ profile _ _ _ ij ik jk t
  refine ⟨?_,z⟩
  by_cases a:someTie g R
  · have b:=z a;omega
  exact without _ _ q prior a
theorem light (g:Graph)(R:Axis→Graph)(q:repairs g R)(prior:low g)(ext:excluded g R)
    (h:Axis)(profile:oneEven g h)(i j k:Axis)(ij:i≠j)(ik:i≠k)(jk:j≠k)
    (u:i≠h)(v:j≠h)(w:k≠h):31≤d g R i+d g R j+d g R k:=by
  have p:=Sum79.thirty _ _ q prior _ _ _ ij ik jk
  by_cases b:ties g R i j k
  · rcases (mix _ _ q prior ext _ profile _ _ _ ij ik jk b).1 with c|c|c
    · exact (u c).elim
    · exact (v c).elim
    · exact (w c).elim
  unfold ties at b;omega
theorem profileA (g:Graph)(R:Axis→Graph)(q:repairs g R)(prior:low g)(ext:excluded g R)
    (h:Axis)(prof:PairBase78.isA g h):86≤total axes (d g R) ∧ (someTie g R→90≤total axes (d g R)):=by
  apply evenOne g R q prior ext h
  exact ⟨by simp [prof.1],fun a ha=>by simp [prof.2 a ha]⟩
#print axioms generic
#print axioms evenOne
#print axioms light
#print axioms profileA
end Totals79
