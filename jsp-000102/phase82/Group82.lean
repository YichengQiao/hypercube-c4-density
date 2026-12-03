import Load82
namespace Group82
open Core75 Fold75 Degree75 Shared78 Project80 Columns79 Projected81 Budget81 Panel82 Load82
set_option maxHeartbeats 1000000
set_option maxRecDepth 5200

abbrev Sites:=Nat→Bool
def separated (i:Axis)(u v:Sites):=
   ∀x∈V,u x=true → v x=false ∧ ∀a:Axis,a≠i→v (step x a)=false
def join (u v:Sites):Sites:=fun x=>u x || v x
-- Each part on the two shores represents the same nonempty set of sites.
inductive Parts (g H:Graph)(i:Axis):Sites→Nat→Prop
  | one (u:Sites) : admitted g H i u→0<volume u→Parts g H i u 1
  | more {u v:Sites}{k l:Nat} : Parts g H i u k→Parts g H i v l→
       separated i u v→Parts g H i (join u v) (k+l)

theorem volumes (i:Axis)(u v:Sites)(h:separated i u v):
    volume (join u v)=volume u+volume v:=by
  unfold volume;rw [←add];apply totalCong
  intro x hx
  cases q:u x
  · simp [join,q]
  simp [join,q,(h x hx q).1]

theorem charges (g H:Graph)(i:Axis)(u v:Sites)(h:separated i u v)(b:Bool):
    load g H i (join u v) b=load g H i u b+load g H i v b:=by
  unfold load slots
  rw [←add];apply totalCong;intro a ha
  rw [←add];apply totalCong;intro x hx
  have ne:=((memCommon i i a).mp ha).1
  have q:u x=true→v x=false ∧ v (step x a)=false:=by
    intro p;obtain ⟨y,z⟩:=h _ hx p;exact ⟨y,z _ ne⟩
  have r:u (step x a)=true→v x=false ∧ v (step x a)=false:=by
    intro p;obtain ⟨y,z⟩:=h _ (small x a hx) p
    have z:=z _ ne;rw [twice]at z;exact ⟨z,y⟩
  have test:∀p q r s a b:Bool,(p=true→r=false ∧ s=false)→(q=true→r=false ∧ s=false)→
     (((p||r)^^(q||s))&&a&&b).toNat=((p^^q)&&a&&b).toNat+((r^^s)&&a&&b).toNat:=by decide +kernel
  exact test _ _ _ _ _ _ q r

theorem many (g H:Graph)(i:Axis)(u:Sites)(k:Nat)(min:Star81.preferred g H i)
    (p:Parts g H i u k):
    2*volume u+8*k+load g H i u true≤load g H i u false:=by
  induction p with
  | one u a b=>exact subset g H i u a min b
  | more a b e h j=>rw [volumes _ _ _ e,charges _ _ _ _ _ e,charges _ _ _ _ _ e];omega
#print axioms many
end Group82
