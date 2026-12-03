import Shore81
namespace Column81
open Core75 Fold75 Shared78 Project80 Columns79 Budget81 Defect80 Parity81
set_option maxHeartbeats 1000000
set_option maxRecDepth 5000

theorem zero (H:Graph)(o:allOdd H)(i:Axis):crossing H i=0:=by
  have h(a:Axis)(p:a∈plane i):total V (defect H i a)=0:=by
    have ne:=Ne.symm ((memCommon i i a).mp p).1
    have z(x:Nat)(hx:x∈V):defect H i a x=0:=by simp [defect,ne,o x hx i a ne]
    rw [totalCong V _ _ z,const,Nat.mul_zero]
  unfold crossing slots
  rw [totalCong _ _ _ h,const,Nat.mul_zero]

theorem sameParity (g H:Graph)(ho:allOdd H)(i:Axis):
    distance g H%2=value g i%2:=by
  have k(l:List Axis):(total l (colCost g H)+total l (PairBase78.col g))%2=
      total l (PairBase78.col H)%2:=by
    induction l with
    | nil=>rfl
    | cons a l ih=>
      have t:=Columns79.parity g H a
      change (colCost g H a+total l (colCost g H)+(PairBase78.col g a+total l (PairBase78.col g)))%2=
        (PairBase78.col H a+total l (PairBase78.col H))%2
      omega
  have y:=k axes
  change (part axes (diff g H)+edgeCount g)%2=edgeCount H%2 at y
  rw [distEq]at y
  have x:=column g i
  have z:=column H i
  have n:=zero H ho i
  omega

theorem bound (g H:Graph)(i:Axis)(p:Star81.preferred g H i):
    colCost g H i≤value g i-2:=by
  by_cases h:colCost g H i=0
  · omega
  have z:=(Shore81.limit g H i p (by omega)).2 (sameParity g H p.1.1 i)
  omega

theorem optimal (g H:Graph)(i:Axis)(near:Star81.nearest g H):
    ∃K,Star81.nearest g K ∧ distance g K=distance g H ∧
        colCost g K i≤value g i-2 ∧
        (∀x∈V,diff g K x i=true→Star81.cost g K x≤3):=by
  obtain ⟨K,p,d⟩:=Star81.choose _ _ i near
  refine ⟨K,p.1,d,bound g K i p,?_⟩
  intro x hx e
  have z:=(Star81.endpoint _ _ _ p x hx).2 e
  have w:=separate (fun a=>Charge79.D g K a x) i
  change _+_=Star81.cost g K x at w
  have v:Charge79.D g K i x=1:=by simp [Charge79.D,e]
  omega
#print axioms optimal
end Column81
