import Exchange85
namespace Subset85
open Core75 Fold75 Shared78 Degree75 Defect80 Exchange85
set_option maxHeartbeats 1800000
set_option maxRecDepth 4500
abbrev Price:=Axis→Axis→Nat→Nat
def totalP (f:Price):=total axes fun a=>total axes fun b=>total V (f a b)
def four (f:Price)(a b:Axis)(x:Nat):=
  f a b x+f a b (step x b)+f b a x+f b a (step x a)
theorem times (f:Price):totalP (four f)=4*totalP f:=by
  let z:=fun a b=>total V (f a b)
  have q(a b:Axis):total V (four f a b)=2*z a b+2*z b a:=by
    unfold four
    rw [add,add,add,repeatSum,repeatSum];unfold z;omega
  have e:=swapTotals axes axes z
  unfold totalP
  simp only [q,add,scale]
  rw [← e];change 2*totalP f+2*totalP f=4*totalP f;omega
theorem bridge (f:Price):totalP f=Charge79.sum (fun a x=>total axes fun b=>f a b x):=by
  apply totalCong;intro a _;exact swapTotals _ _ _
def one (P:Graph)(a b:Axis)(x:Nat):=if a=b then 0 else marked P a x
def odd (P:Graph)(a b:Axis)(x:Nat):=if a=b then 0 else 1-defect P a b x
def bill (U W:Graph)(a b:Axis)(x:Nat):=
  if on U x a then max (defect U a b x) (defect W a b x) else 0
def contained (U W:Graph):=∀x∈V,∀a:Axis,on U x a=true→on W x a=true
theorem face (U W:Graph)(h:contained U W)(a b:Axis)(x:Nat)(hx:x∈V):
    2*four (bill U W) a b x+odd U a b x+odd W a b x≤
    four (one U) a b x+four (one W) a b x:=by
  have t:∀u v w z i j k l:Bool,(u=true→i=true)→(v=true→j=true)→
      (w=true→k=true)→(z=true→l=true)→
      let q:=(even (u,v,w,z)).toNat
      let r:=(even (i,j,k,l)).toNat
      let m:=max q r
      2*((if u then m else 0)+(if v then m else 0)+(if w then m else 0)+(if z then m else 0))+
        (1-q)+(1-r)≤u.toNat+v.toNat+w.toNat+z.toNat+(i.toNat+j.toNat+k.toNat+l.toNat):=by decide +kernel
  unfold four bill odd one
  simp only [Defect80.move, Defect80.swap U b a x, Defect80.swap W b a x]
  by_cases n:a=b
  · simp [defect,n]
  simp only [defect,if_neg n,if_neg (Ne.symm n)]
  exact t _ _ _ _ _ _ _ _ (h _ hx _) (h _ (small x b hx) _) (h _ hx _) (h _ (small x a hx) _)
theorem mass (P:Graph):totalP (one P)=14*edgeCount P:=by
  have c:∀a:Axis,total axes (fun b=>if a=b then 0 else 1)=7:=by decide +kernel
  have e(a:Axis)(x:Nat):total axes (fun b=>one P a b x)=7*marked P a x:=by
    unfold one marked;cases on P x a <;>simp [const,c]
  rw [bridge]
  simp only [Charge79.sum,e,scale]
  have t:=weight P;unfold Charge79.sum at t;omega
def burden (U W:Graph)(a:Axis)(x:Nat):=
  if on U x a then max (incident U a x) (incident W a x) else 0
theorem bills (U W:Graph):Charge79.sum (burden U W)≤totalP (bill U W):=by
  rw [bridge]
  apply Charge79.le
  intro a x _
  unfold burden bill
  cases e:on U x a
  · simp [e]
  simp only [e,↓reduceIte]
  apply Nat.max_le.mpr
  constructor
  · exact totalLe _ _ _ (fun b _=>Nat.le_max_left _ _)
  · exact totalLe _ _ _ (fun b _=>Nat.le_max_right _ _)
theorem unionBound (U W:Graph)(h:contained U W):
    8*Charge79.sum (burden U W)+totalP (odd U)+totalP (odd W)
      ≤56*(edgeCount U+edgeCount W):=by
  have z:=totalLe axes _ _ (fun a _=>totalLe axes _ _ (fun b _=>totalLe V _ _ (face U W h a b)))
  simp only [add,scale]at z
  change 2*totalP (four (bill U W))+totalP (odd U)+totalP (odd W)≤
      totalP (four (one U))+totalP (four (one W))at z
  rw [times,times,times,mass,mass] at z
  have := bills U W
  omega
theorem parity (g W:Graph)(p:Ledger80.represents g W):totalP (odd W)=scaled g:=by
  rw [bridge];apply totalCong;intro a _;apply totalCong;intro x hx
  apply totalCong;intro b _
  unfold odd defect
  by_cases n:a=b
  · simp [n]
  simp only [if_neg n,p x hx a b n]
  cases even (shape (on W) a b x) <;> rfl
def high (U W:Graph):=∀x∈V,∀a:Axis,on U x a=true→4≤incident W a x
theorem core (g U W:Graph)(p:Ledger80.represents g W)(du:edgeCount U=11)(dw:edgeCount W=15)
   (h:contained U W)(t:high U W)(d:8*57≤scaled g):
   totalP (odd U)≤8*37 :=by
  have z:=unionBound _ _ h
  rw [parity _ _ p,du,dw] at z
  have m(a:Axis)(x:Nat)(hx:x∈V):4*marked U a x≤burden U W a x:=by
    unfold marked burden
    cases e:on U x a
    · simp
    have:=t _ hx _ e
    simp;omega
  have q:=Charge79.le _ _ m
  simp only [Charge79.sum,scale]at q
  change 4*Charge79.sum (marked U)≤Charge79.sum (burden U W)at q
  rw [weight,du]at q
  omega
theorem noEleven (g W:Graph)(p:Ledger80.represents g W)(dw:edgeCount W=15)
   (d:8*57≤scaled g)
   (census:∀U,contained U W→edgeCount U=11→totalP (odd U)≤8*37→
       8*Charge79.sum (burden U W)+totalP (odd U)+scaled g≤56*26→¬high U W):
   ∀U,contained U W→edgeCount U=11→
      ∃a:Axis,∃x∈V,on U x a=true ∧ 4≤incident g a x :=by
  intro U h du
  apply Classical.byContradiction;intro no
  have t:high U W:=by
    intro x hx a hy
    have k:=Ledger80.complementary g W p a x hx
    have l:¬4≤incident g a x:=fun e=>no ⟨a,x,hx,hy,e⟩
    unfold Ledger80.loss at k
    omega
  have b:=unionBound U W h
  rw [parity _ _ p,du,dw]at b
  exact census U h du (core g U W p du dw h t d) b t
#print axioms noEleven
#print axioms unionBound
#print axioms core
end Subset85
