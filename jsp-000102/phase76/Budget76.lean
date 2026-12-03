import Edge76
namespace Budget76
open Core75 Fold75 Degree75 Balance75 Bound75 Repair75 Edge76
set_option maxHeartbeats 1700000
set_option maxRecDepth 6500

def TT (r:Graph) (k:Axis) (e:Key):= on r e.2 k && on r (step e.2 e.1) k
theorem tt (r:Graph) (k:Axis) (x:Nat) (a:Axis):
    TT r k (slot x a) = (on r x k && on r (step x a) k):=by
  cases h:x.testBit a.val <;>simp [TT,slot,h,twice,Bool.and_comm]

def yes (r:Graph) (k:Axis) (q:Graph) (e:Key):= (TT r k e && value q e).toNat
def uncharged (g r:Graph) (k:Axis) (e:Key):= (!(TT r k e) && value (extras g r) e).toNat
def waste (g r:Graph) (k:Axis):=sum (uncharged g r k)+sum (yes r k (extras r g))

theorem plusYes (g r:Graph) (k:Axis):
    sum (yes r k (extras g r))+sum (uncharged g r k)=delta g r:=by
  change _+_=sum (w (extras g r))
  rw [←Edge76.plus]
  apply Edge76.eq;intro t _
  unfold uncharged yes
  change _= (value (extras g r) t).toNat
  cases TT r k t <;>simp

def count (u:Key→Nat) (i:Axis):=total V fun x=>u (slot x i)
theorem extra (a b:Graph) (x:Nat) (i:Axis):
    on (extras a b) x i=(on b x i && !on a x i):=rfl

theorem accounting (g r:Graph) (sq:free g) (k:Axis) (keep:agrees g r k):
    verFaces (on r) k solid + 8*waste g r k ≤ verFaces (on r) k twin + 8*delta g r:=by
  let A:=yes r k (extras g r)
  let R:=yes r k (extras r g)
  have point (j:Axis) (ne:j≠k) (x:Nat) (hx:x∈V):
      solid (shape (on r) k j x)+R (slot x j)+R (slot (step x k) j) ≤
      twin (shape (on r) k j x)+A (slot x j)+A (slot (step x k) j):=by
    have t:on r (step (step x k) j) k=on r (step x j) k:=by rw [commute,same]
    have z:=noSolid g sq k j (Ne.symm ne) x hx
    unfold shape at z
    rw [←keep x hx,←keep _ (small x j hx)] at z
    have f:∀u v a b c d:Bool,solid (u,v,a,b)=0 →
        solid (u,v,c,d)+((u&&v)&&(a&& !c)).toNat+((u&&v)&&(b&& !d)).toNat≤
        twin (u,v,c,d)+((u&&v)&&(c&& !a)).toNat+((u&&v)&&(d&& !b)).toNat:=by decide +kernel
    simp only [A,R,yes,shape,tt,get,extra,t,same]
    exact f _ _ _ _ _ _ z
  have q(j:Axis)(ne:j≠k):
      census (on r) k j solid+2*count R j≤census (on r) k j twin+2*count A j:=by
    have w:=totalLe V _ _ (point j ne)
    simp only [add] at w
    rw [repeatSum (fun x=>R (slot x j)) k,repeatSum (fun x=>A (slot x j)) k] at w
    change census (on r) k j solid+count R j+count R j≤census (on r) k j twin+count A j+count A j at w
    omega
  have p (a b:Axis):
      vf (on r) k solid a b + 2*ver k (count R) a b ≤
      vf (on r) k twin a b + 2*ver k (count A) a b :=by
    by_cases u:a=k <;>by_cases v:b=k <;>simp [vf,ver,u,v,q]
  have z:=monoBox _ _ p
  simp only [Balance75.plus,times] at z
  change verFaces (on r) k solid+2*box (ver k (count R)) ≤ verFaces (on r) k twin+2*box (ver k (count A)) at z
  have h:=verCount (count R) k
  have i:=verCount (count A) k
  have j:count R k=0:=by
    have f(x:Nat)(hx:x∈V):R (slot x k)=0:=by
      simp [R,yes,get,extra,keep x hx]
    unfold count;rw [totalCong _ _ (fun _=>0) f,const];simp
  have a:total axes (count A)=2*sum A:=double _
  have b:total axes (count R)=2*sum R:=double _
  have c:sum A+sum (uncharged g r k)=delta g r:=plusYes _ _ _
  change _+8*(sum (uncharged g r k)+sum R)≤_
  omega

theorem cost (g r:Graph) (sq:free g) (k:Axis) (keep:agrees g r k) (odd:oddShores r k):
    24*edgeCount g+12*delta g r+7*Q (on r)+Q (fold (on r) k)+
      12*waste g r k ≤16384+24*delta r g:=by
  have e:=identity r k
  have z:=accounting g r sq k keep
  have h:=oddFold r k odd
  have l:=difference g r
  dsimp only at e
  omega

#print axioms cost
end Budget76
