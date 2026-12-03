import Fine79
namespace Slot79
open Core75 Fold75 Bound75 Repair75 Shared78 Inside79 Charge79
open Pivot79 (switch)
set_option maxHeartbeats 900000
set_option maxRecDepth 4300
def edits (g H:Graph)(i:Axis):=total V (D g H i)
def distant (g H:Graph)(m:Mark)(i:Axis)(x:Nat):=if N m i x=0 then D g H i x else 0
def rule (g H:Graph)(m p:Mark)(i:Axis):=∀x∈V, N m i x≤1 ∧
    (N m i x=1 → diff g H x i=(!slope p x i))
theorem slot (g H:Graph)(m p:Mark)(i:Axis)(sub:∀x∈V,p x=true→m x=true)
    (r:rule g H m p i):
    edits g (switch H p) i=2*volume m+total V (distant g H m i) ∧
    edits g H i+2*volume p=edits g (switch H p) i:=by
  have test:∀u v a b d:Bool,(a=true→u=true)→(b=true→v=true)→
      let n:=u.toNat+v.toNat
      n≤1 → (n=1 → d=(!(a^^b))) →
      move d a b=n+(if n=0 then d.toNat else 0) ∧
      d.toNat+(a.toNat+b.toNat)=move d a b:=by decide +kernel
  have z(x:Nat)(hx:x∈V):D g (switch H p) i x=N m i x+distant g H m i x ∧
      D g H i x+N p i x=D g (switch H p) i x:=by
    rw [Budget79.cost]
    exact test _ _ _ _ _ (sub x hx) (sub _ (small x i hx)) (r x hx).1 (r x hx).2
  have a:=totalCong V _ _ (fun x hx=>(z x hx).1)
  have b:=totalCong V _ _ (fun x hx=>(z x hx).2)
  simp only [add,both] at a b
  exact ⟨a,b⟩
theorem horizontal (g r H:Graph)(p:Mark)(i:Axis)
    (match0:Pivot79.fit H r i p)(keep:agrees g r i):
    2*distance g r+edits g (switch H p) i=2*distance g (switch H p):=by
  have k:=Positive79.recover H r p i match0
  have q(a:Axis):edits g r a+(if a=i then edits g (switch H p) a else 0)=edits g (switch H p) a:=by
    by_cases same:a=i
    · subst a
      have z:edits g r i=0:=by
        unfold edits;rw [totalCong V _ (fun _=>0) (by intro x hx;simp [D,diff,keep x hx]),const];omega
      simp [z]
    rw [if_neg same,Nat.add_zero]
    apply totalCong;intro x hx
    simp only [D,diff,k x hx a same]
  have v:=totalCong axes _ _ (fun a _=>q a)
  rw [add,pick _ Sites75.nodup,if_pos (Sites75.member i)] at v
  change sum (D g r)+edits g (switch H p) i=sum (D g (switch H p)) at v
  rw [totalD,totalD] at v
  exact v
theorem fullCost (g r H:Graph)(m p:Mark)(i:Axis)
    (match0:Pivot79.fit H r i p)(keep:agrees g r i)(eq:distance g (switch H p)=15)
    (sub:∀x∈V,p x=true→m x=true)(rd:rule g H m p i):
    distance g r+volume m≤15 ∧ 2*distance g r+2*volume p+edits g H i=30:=by
  have z:=slot g H m p i sub rd
  have h:=horizontal g r H p i match0 keep
  omega
#print axioms fullCost
end Slot79
