import Star81
namespace Parity81
open Core75 Fold75 Degree75 Shared78 Project80 PairBase78 Budget81 Defect80
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000

def value (g:Graph)(i:Axis):=crossing g i/4
def cost (g:Graph)(i j:Axis):=if i=j then 0 else total V (fun x=>m g i j x/2)/4

theorem exchange (g:Graph)(i j:Axis):m g i j=m g j i:=by
  funext x;unfold m;omega
theorem turn (g:Graph)(i j:Axis)(x:Nat):m g i j (step x i)=m g i j x:=by
  unfold m;rw [twice,commute x i j,same,same];omega

theorem pair (g:Graph)(i j:Axis)(h:i≠j):
    total V (defect g i j)+4*(col g i+col g j)=256+8*cost g i j:=by
  have e(x:Nat):defect g i j x+m g i j x=1+2*(m g i j x/2):=by
    unfold defect;rw [if_neg h]
    have a:∀u v w z:Bool,
       let k:=u.toNat+v.toNat+w.toNat+z.toNat
       (even (u,v,w,z)).toNat+k=1+2*(k/2):=by decide +kernel
    exact a _ _ _ _
  have q:=totalCong V _ _ (fun x _=>e x)
  rw [add,add,const,scale]at q
  let k:=fun x=>m g i j x/2
  obtain ⟨s,t⟩:=PairBase78.four k i j h (by intro x;simp [k,turn])
     (by intro x;unfold k;rw [exchange g i j,turn])
  have r:total V (m g i j)=4*(col g i+col g j):=by
    have a:=dc g i
    have b:=dc g j
    unfold m;rw [add,add,add,repeatSum (fun y=>(on g y i).toNat),repeatSum (fun y=>(on g y j).toNat)]
    unfold dir at a b;omega
  change total V (defect g i j)+total V (m g i j)=256+2*total V k at q
  unfold cost;rw [if_neg h];change _=256+8*(total V k/4)
  omega

theorem column (g:Graph)(i:Axis):crossing g i=4*value g i ∧
    value g i+6*col g i+edgeCount g=448+2*total axes (cost g i):=by
  have q:=totalCong (plane i) _ _ (fun j hj=>pair g i j (Ne.symm ((memCommon i i j).mp hj).1))
  simp only [add,scale,const,seven]at q
  change crossing g i + 4*(7*col g i+total (plane i) (col g))=_ at q
  have x:=separate (col g) i
  change _+_=edgeCount g at x
  have y:=separate (cost g i) i
  have d:cost g i i=0:=by simp [cost]
  unfold value
  omega

theorem mass (g:Graph):4*total axes (value g)=scaled g:=by
  have y(i:Axis):4*value g i=total V (incident g i):=by
    rw [←(column g i).1];unfold crossing slots
    have h:=separate (fun a=>total V (defect g i a)) i
    have eq:total V (defect g i i)=0:=by
      have z:∀x,defect g i i x=0:=by intro x;simp [defect]
      change total V (fun x=>defect g i i x)=0
      simp only [z,const,Nat.mul_zero]
    rw [eq,Nat.add_zero]at h
    rw [h,swapTotals];rfl
  rw [←scale]
  exact totalCong axes _ _ (fun i _=>y i)

theorem evenTotal (f:Axis→Axis→Nat)(d:∀i,f i i=0)(s:∀i j,f i j=f j i)
    (l:List Axis):∃u,total l (fun i=>total l (f i))=2*u:=by
  induction l with
  | nil=>exact ⟨0,rfl⟩
  | cons i l ih=>
    obtain ⟨u,t⟩:=ih
    refine ⟨u+total l (f i),?_⟩
    have a:total l (fun j=>f j i)=total l (f i):=totalCong _ _ _ (fun j _=>s j i)
    simp only [total,List.map_cons,List.sum_cons]
    change f i i+total l (f i)+total l (fun j=>f j i+total l (f j))=2*(u+total l (f i))
    rw [d,add,t,a];omega

theorem physical (g:Graph):
    ∃N,scaled g=8*N ∧ N%2=edgeCount g%2 ∧
    total axes (value g)=2*N ∧ (∀i,value g i%2=edgeCount g%2):=by
  have a:=mass g
  have q:=totalCong axes _ _ (fun i _=>(column g i).2)
  simp only [add,scale,const]at q
  change total axes (value g)+6*edgeCount g+8*edgeCount g=8*448+2*_ at q
  have d(i:Axis):cost g i i=0:=by simp [cost]
  have s(i j:Axis):cost g i j=cost g j i:=by
    unfold cost;rw [exchange g i j];by_cases t:i=j <;> simp [t,eq_comm]
  obtain ⟨u,p⟩:=evenTotal (cost g) d s axes
  rw [p] at q
  have odd: (total axes (value g)/2)%2=edgeCount g%2:=by omega
  refine ⟨total axes (value g)/2,by omega,odd,by omega,fun i=>?_⟩
  have x:=(column g i).2
  omega
#print axioms physical
end Parity81
