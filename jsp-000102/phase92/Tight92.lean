import Bridge91
namespace Tight92
open Core75 Fold75 Degree75 Balance75 Bound75 Repair75 Edge76 Budget76
set_option maxHeartbeats 1900000
set_option maxRecDepth 6500
theorem accounting (g r:Graph) (sq:free g) (k:Axis) (keep:agrees g r k):
    verFaces (on r) k solid + verFaces (on g) k twin + 8*waste g r k = verFaces (on r) k twin + 8*delta g r:=by
  let A:=yes r k (extras g r)
  let R:=yes r k (extras r g)
  have point (j:Axis) (ne:j≠k) (x:Nat) (hx:x∈V):
      solid (shape (on r) k j x)+twin (shape (on g) k j x)+R (slot x j)+R (slot (step x k) j) =
      twin (shape (on r) k j x)+A (slot x j)+A (slot (step x k) j):=by
    have t:on r (step (step x k) j) k=on r (step x j) k:=by rw [commute,same]
    have z:=noSolid g sq k j (Ne.symm ne) x hx
    unfold shape at z
    rw [←keep x hx,←keep _ (small x j hx)] at z
    have f:∀u v a b c d:Bool,solid (u,v,a,b)=0 →
        solid (u,v,c,d)+twin (u,v,a,b)+((u&&v)&&(a&& !c)).toNat+((u&&v)&&(b&& !d)).toNat=
        twin (u,v,c,d)+((u&&v)&&(c&& !a)).toNat+((u&&v)&&(d&& !b)).toNat:=by decide +kernel
    simp only [A,R,yes,shape,tt,get,extra,t,same]
    rw [←keep x hx,←keep _ (small x j hx)]
    exact f _ _ _ _ _ _ z
  have q(j:Axis)(ne:j≠k):
      census (on r) k j solid+census (on g) k j twin+2*count R j=census (on r) k j twin+2*count A j:=by
    have w:=totalCong V _ _ (point j ne)
    simp only [add] at w
    rw [repeatSum (fun x=>R (slot x j)) k,repeatSum (fun x=>A (slot x j)) k] at w
    change census (on r) k j solid+census (on g) k j twin+count R j+count R j=census (on r) k j twin+count A j+count A j at w
    omega
  have p (a b:Axis):
      vf (on r) k solid a b + vf (on g) k twin a b + 2*ver k (count R) a b =
      vf (on r) k twin a b + 2*ver k (count A) a b :=by
    by_cases u:a=k <;>by_cases v:b=k <;>simp [vf,ver,u,v,q]
  have z:=congrArg box (funext fun a=>funext fun b=>p a b)
  simp only [Balance75.plus,times] at z
  change verFaces (on r) k solid+verFaces (on g) k twin+2*box (ver k (count R)) = verFaces (on r) k twin+2*box (ver k (count A)) at z
  have h:=verCount (count R) k
  have i:=verCount (count A) k
  have j:count R k=0:=by
    have f(x:Nat)(hx:x∈V):R (slot x k)=0:=by
      simp [R,yes,get,extra,keep x hx]
    unfold count;rw [totalCong _ _ (fun _=>0) f,const];simp
  have jj:count A k=0:=by
    have f(x:Nat)(hx:x∈V):A (slot x k)=0:=by simp [A,yes,get,extra,keep x hx]
    unfold count;rw [totalCong _ _ _ f,const];simp
  have a:total axes (count A)=2*sum A:=double _
  have b:total axes (count R)=2*sum R:=double _
  have c:sum A+sum (uncharged g r k)=delta g r:=plusYes _ _ _
  change _+8*(sum (uncharged g r k)+sum R)=_
  omega

theorem exactCost (g r:Graph)(sq:free g)(k:Axis)(keep:agrees g r k)(o:oddShores r k):
    let p:=(Q (on r)+Q (fold (on r) k))/6
    let v:=verFaces (on g) k twin/8
    4*edgeCount g+2*(delta g r+waste g r k+v)+Q (on r)+p=2730+4*delta r g:=by
  have e:=identity r k
  have z:=Tight92.accounting g r sq k keep
  have h:=oddFold r k o
  have d:=Bridge91.noDn r k o
  have j:=Sectors76.entire r k o
  have l:=difference g r
  obtain ⟨t,v⟩:=Bridge91.vertical g k false
  change verFaces (on g) k twin=8*t at v
  dsimp only at e j ⊢
  omega
#print axioms exactCost
end Tight92
