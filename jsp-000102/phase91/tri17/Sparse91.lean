import Matching91
import Extra91
import Rows91

namespace Sparse91
open Core75 Fold75 Degree75 Balance75 Bound75 Repair75 Edge76 Budget76 Matching91
set_option maxHeartbeats 2000000
set_option maxRecDepth 6000

theorem horizontal (g r:Graph) (ok:free g) (k:Axis) (odd:oddShores r k)
    (sub:subgraph r g) (a b:Axis) (ak:a≠k) (bk:b≠k) (ab:a≠b):
    eqs (on g) a b≤eqs (on r) a b:=by
  have test:∀p q u v P Q U W:Bool,
      (p=true→P=true) → (q=true→Q=true) → (u=true→U=true) → (v=true→W=true) →
      even (p,q,u,v)=false → solid (P,Q,U,W)=0 → up (P,Q,U,W)+dn (p,q,u,v)=0:=by decide +kernel
  have z(x:Nat)(h:x∈V):up (shape (on g) a b x)+dn (shape (on r) a b x)=0:=by
    exact test _ _ _ _ _ _ _ _ (sub x h a) (sub _ (small x b h) a)
       (sub x h b) (sub _ (small x a h) b)
       (odd x (List.mem_range.mp h) a b ab ak bk) (noSolid g ok a b ab x h)
  have e:=totalCong V _ _ z
  rw [add,const]at e
  change census (on g) a b up+census (on r) a b dn=0 at e
  have p:=score (on g) (same g) a b
  have q:=score (on r) (same r) a b
  omega

theorem vertical (g r:Graph) (k i:Axis) (keep:agrees g r k) (sub:subgraph r g):
    eqs (on g) k i ≤ eqs (on r) k i + count (yes r k (extras r g)) i:=by
  let f:=fun (G:Graph) x=>equal (on G x k) (on G x i)
  have t (x:Nat)(h:x∈V):f g x+f g (step x i)≤
      f r x+f r (step x i)+2*yes r k (extras r g) (slot x i):=by
    unfold f yes
    rw [tt,Edge76.get,extra,←keep x h,←keep _ (small x i h),same g,same r]
    have m:∀u v a b:Bool,(a=true→b=true)→
       equal u b+equal v b ≤ equal u a+equal v a +2*((u&&v)&&(b&& !a)).toNat:=by decide +kernel
    exact m _ _ _ _ (sub x h i)
  have w:=totalLe V _ _ t
  simp only [add,scale,repeatSum]at w
  change eqs (on g) k i+eqs (on g) k i ≤ eqs (on r) k i+eqs (on r) k i+
     2*count (yes r k (extras r g)) i at w
  omega

theorem drop (g r:Graph) (ok:free g) (k:Axis) (keep:agrees g r k)
    (odd:oddShores r k) (sub:subgraph r g) (zero:delta g r=0):
    3*delta r g+Q (on g)≤Q (on r)+waste g r k:=by
  let R:=yes r k (extras r g)
  have p(a b:Axis):eqs (on g) a b≤eqs (on r) a b+ver k (count R) a b:=by
    by_cases ab:a=b
    · subst b;rw [diag,diag];omega
    by_cases ak:a=k
    · subst a;simpa [ver,Ne.symm ab,R]using vertical g r k b keep sub
    by_cases bk:b=k
    · subst b;rw [sym (on g) a k,sym (on r) a k]
      simpa [ver,ak,R]using vertical g r k a keep sub
    have v:=horizontal g r ok k odd sub a b ak bk ab
    omega
  have q:=monoBox _ _ p
  rw [Balance75.plus]at q
  change gross (on g)≤gross (on r)+box (ver k (count R)) at q
  rw [measured,measured,countG,countG]at q
  have c:=verCount (count R) k
  have d:total axes (count R)=2*sum R:=double R
  have h:=difference g r
  change _≤_+(_+sum R)
  omega

def loss (d:Nat):=(5-d)*(5-d)
theorem squarePrice (g r:Graph) (ok:free g) (k:Axis) (keep:agrees g r k)
    (odd:oddShores r k) (sub:subgraph r g) (zero:delta g r=0):
    4*delta r g≤total V (fun x=>loss (atV (on r) x))+2*waste g r k:=by
  have p:=drop g r ok k keep odd sub zero
  have lin:∀a b:Fin 9,a.val≤b.val→
      2*charge a.val+a.val≤2*charge b.val+b.val+loss a.val:=by decide +kernel
  have point (x:Nat)(h:x∈V):
      2*charge (atV (on r) x)+atV (on r) x ≤
      2*charge (atV (on g) x)+atV (on g) x+loss (atV (on r) x):=by
    have v:atV (on r) x≤atV (on g) x:=by
      apply totalLe;intro a _
      cases e:on r x a
      · simp
      · rw [sub x h a e];exact Nat.le_refl _
    have z:=splitCount (on g x)
    change atV (on g) x+_=8 at z
    exact lin ⟨atV (on r) x,by omega⟩ ⟨atV (on g) x,by omega⟩ v
  have a:=totalLe V _ _ point
  simp only [add,scale,←countV,countG]at a
  change 2*Q (on r)+2*edgeCount r ≤ 2*Q (on g)+2*edgeCount g+_ at a
  have d:=difference g r
  omega

theorem three (g r:Graph) (ok:free g) (k:Axis) (keep:agrees g r k)
    (odd:oddShores r k) (n:delta g r+delta r g≤3):edgeCount g≤682:=by
  by_cases h:683≤edgeCount g
  · have a:=Sharp76.threeDeletions g r ok h k keep odd
    have zero:delta g r=0:=by omega
    have z:edgeCount (extras g r)=0:=zero
    have sub:subgraph r g:=by
      intro x hx i e
      cases t:on g x i
      · have u:w (extras g r) (slot x i)=1:=by simp [w,Edge76.get,extra,t,e]
        have q:=Edge76.le (single (slot x i) 1) (w (extras g r)) (by
          intro b _;by_cases v:b=slot x i <;>simp [single,v,u])
        rw [singles _ (good x i hx),mass,z] at q
        omega
      · rfl
    have c:=squarePrice g r ok k keep odd sub zero
    have b:=Budget76.cost g r ok k keep odd
    have s:=Sectors76.entire r k odd
    dsimp only at s
    let p:=(Q (on r)+Q (fold (on r) k))/6
    have e:Q (on r)+Q (fold (on r) k)=4+6*p:=by unfold p;omega
    have v:=Extra91.bound r k odd p e (by omega)
    change total V (fun x=>loss (atV (on r) x))≤Q (on r)+p+1 at v
    omega
  · omega

open Ledger80 Rows91
theorem pattern (g W:Graph) (k:Axis) (ok:free g) (rep:represents g W)
    (size:edgeCount (residue W k) ≤3):edgeCount g≤682:=by
  let U:=residue W k
  let R:=xorWord g U
  have keep:agrees g R k:=by
    intro x _
    change (on g x k ^^ on (residue W k) x k)=on g x k
    simp [Rows91.vertical]
  have eq (x:Nat) (i:Axis)(p:i≠k):on R x i=on (xorWord g W) x i:=by
    change (on g x i ^^ on (residue W k) x i)=(on g x i ^^ on W x i)
    rw [Rows91.horizontal _ _ _ p]
  have o:oddShores R k:=by
    intro x hx a b n p q
    have v:=(Ledger80.parity g W).mpr rep x (List.mem_range.mpr hx) a b n
    unfold shape
    rw [eq _ a p,eq _ a p,eq _ b q,eq _ b q]
    exact v
  have d:Shared78.distance g R≤3:=by unfold R;rw [Ledger80.cost];exact size
  exact Sparse91.three g R ok k keep o d

#print axioms squarePrice
#print axioms three
#print axioms pattern
end Sparse91
