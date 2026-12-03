import Budget81
namespace Star81
open Core75 Fold75 Degree75 Shared78 Project80 Columns79 Projected81
open Pivot79 (switch oddSwitch onSwitch)
open Charge79 (D)
set_option maxHeartbeats 700000
set_option maxRecDepth 5000
def dot (x:Nat):=fun y:Nat=>decide (y=x)
def star (H:Graph)(x:Nat):=switch H (dot x)
def cost (g H:Graph)(x:Nat):=total axes fun i=>D g H i x

theorem col (g H:Graph)(i:Axis)(x:Nat)(hx:x∈V):
    colCost g (star H x) i+2*D g H i x=colCost g H i+1:=by
  let F:=fun k y:Nat=>(if y=x then k else 0)+(if y=step x i then k else 0)
  have c(k:Nat):total V (F k)=2*k:=by
    unfold F;rw [add,pick V List.nodup_range x (fun _=>k),pick V List.nodup_range (step x i) (fun _=>k),if_pos hx,if_pos (small x i hx)];omega
  have ne:=Sites75.stepNe x i
  have b(y:Nat):D g (star H x) i y+F (2*D g H i x) y = D g H i y+F 1 y:=by
    unfold star D diff
    rw [onSwitch]
    by_cases p:y=x
    · subst y
      simp [F,slope,dot,ne,Ne.symm ne]
      cases on g x i <;>cases on H x i <;>decide
    by_cases q:y=step x i
    · subst y
      simp [F,slope,dot,twice,same,ne,Ne.symm ne]
      cases on g x i <;>cases on H x i <;>decide
    have h:step y i≠x:=by intro e; apply q; rw [←e,twice]
    simp [F,slope,dot,p,q,h]
  have h:=totalCong V _ _ (fun y _=>b y)
  rw [add,c,add,c] at h
  change Slot79.edits g (star H x) i+_=Slot79.edits g H i+_ at h
  rw [Columns79.price,Columns79.price] at h
  omega

theorem price (g H:Graph)(x:Nat)(hx:x∈V):
    distance g (star H x)+2*cost g H x=distance g H+8:=by
  have s:=totalCong axes _ _ (fun i _=>col g H i x hx)
  rw [add,add,scale,const]at s
  change part axes (diff g (star H x))+2*cost g H x=part axes (diff g H)+8 at s
  rw [distEq,distEq]at s
  exact s

def nearest (g H:Graph):=allOdd H ∧ ∀ h, allOdd h→distance g H≤distance g h
def preferred (g H:Graph)(i:Axis):=nearest g H ∧
  ∀h,allOdd h→distance g h=distance g H→colCost g H i≤colCost g h i

theorem choose (g H:Graph)(i:Axis)(near:nearest g H):
    ∃K,preferred g K i ∧ distance g K=distance g H:=by
  let P:=fun h=>allOdd h ∧ distance g h=distance g H
  have main(n:Nat)(h:∃K,P K ∧ colCost g K i≤n):∃ K,P K ∧ ∀q,P q→colCost g K i≤colCost g q i:=by
    induction n with
    | zero=>
      obtain ⟨j,u,v⟩:=h
      exact ⟨j,u,by intro q _; omega⟩
    | succ n ih=>
      by_cases z:∃K,P K ∧ colCost g K i≤n
      · exact ih z
      obtain ⟨j,u,v⟩:=h
      refine ⟨j,u,fun q p=>?_⟩
      have a:¬colCost g q i≤n:=fun w=>z ⟨q,p,w⟩
      omega
  obtain ⟨K,⟨o,s⟩,m⟩:=main (colCost g H i) ⟨H,⟨near.1,rfl⟩,Nat.le_refl _⟩
  exact ⟨K,⟨⟨o,by rw [s];exact near.2⟩,fun q a b=>m q ⟨a,b.trans s⟩⟩,s⟩

theorem endpoint (g H:Graph)(i:Axis)(h:preferred g H i)(x:Nat)(hx:x∈V):
    cost g H x≤4 ∧ (diff g H x i=true→total (plane i) (fun a=>D g H a x)≤2):=by
  have odd:allOdd (star H x):=oddSwitch H (dot x) h.1.1
  have c:=price g H x hx
  have l:=h.1.2 _ odd
  refine ⟨by omega,fun eq=>?_⟩
  have d:=col g H i x hx
  have e:D g H i x=1:=by simp [D,eq]
  have p:=separate (fun a=>D g H a x) i
  change _+_=cost g H x at p
  by_cases b:distance g (star H x)=distance g H
  · have q:=h.2 _ odd b
    omega
  omega
#print axioms choose
#print axioms endpoint
end Star81
