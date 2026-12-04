import Price92
import Path92
namespace Pop92
open Core75 Fold75 Degree75 Bound75 Repair75 Sites75 Sectors76 Matching91 Price92
set_option maxRecDepth 4500
set_option maxHeartbeats 650000
theorem point(g r:Graph)(s:subgraph r g)(x:Nat)(h:x∈V)(l:3≤deg r x):
    let M:=extras r g
    chargeG r x≤deg M x+internal M x+2*chargeG g x ∧
    (chargeG g x=0→chargeG r x=deg M x+internal M x→
     deg M x≤2 ∧ (deg M x=2→deg g x=5)):=by
  have b:=splitCount (on g x)
  change deg g x+_=8 at b
  have c:=splitD g r s x h
  have t:∀d e:Fin 9,3≤d.val→d.val≤e.val→
     let n:=e.val-d.val
     let a:=if 2≤n then 1 else 0
     charge d.val≤n+a+2*charge e.val ∧
     (charge e.val=0→charge d.val=n+a→n≤2 ∧ (n=2→e.val=5)):=by decide +kernel
  have j:=t ⟨deg r x,by omega⟩ ⟨deg g x,by omega⟩ l (show deg r x≤deg g x by omega)
  dsimp only at j
  rw [show deg g x-deg r x=deg (extras r g) x by omega] at j
  exact j
theorem sideCharge(g r:Graph)(s:subgraph r g)(lo:∀x∈V,3≤deg r x)(n:delta r g=5)(b:Bool):
    half b (chargeG r)≤5+half b (internal (extras r g))+2*half b (chargeG g):=by
  let M:=extras r g
  have t:half b (deg M)=5:=(oneSide M b).trans n
  rw [←t]
  unfold half;rw [←scale,←add,←add]
  apply totalLe;intro x h
  by_cases z:label x=b
  · simp only [if_pos z];exact (point g r s x h (lo x h)).1
  simp only [if_neg z];omega

theorem tight (g r:Graph)(f:free g)(n:683≤edgeCount g)(k:Axis)
    (b:agrees g r k)(o:oddShores r k)(s:subgraph r g)(a:delta g r=0)(m:delta r g=5):
    let M:=extras r g
    half true (internal M)=2 ∧
    (∀x∈V,deg M x≤2 ∧ (deg M x=2→5≤Tournament92.localCost g r k x)):=by
  have L:=Price92.rows g r f n k b o s a m
  dsimp only at L
  have lo:∀x∈V,3≤deg r x:=by
    by_cases t:Q (on g)=0
    · exact Tournament92.five _ _ f k b o s m t
    exact Tournament92.fiveOne _ _ f k b o s m (by omega) (by omega) (by omega)
  let M:=extras r g
  have h(u:Bool):half u (chargeG r)≤5+half u (internal M)+2*half u (chargeG g):=sideCharge _ _ s lo m u
  have j(u:Bool):half u (internal M)≤2:=Price92.count M u m
  have t(u:Graph):half true (chargeG u)+half false (chargeG u)=Q (on u):=both _
  have d:=t g;have e:=t r
  have y:=h true;have z:=h false
  have u:=j true;have v:=j false
  have i:=Price92.budget r k o true
  have p:=Price92.budget r k o false
  have zero:Q (on g)=0:=by omega
  have R:Q (on r)=14:=by omega
  have B:half true (internal M)=2:=by omega
  have C:half false (internal M)=2:=by omega
  have qg(x:Nat)(hx:x∈V):chargeG g x=0:=by
    have w:=one V List.nodup_range x hx (chargeG g)
    change chargeG g x≤Q (on g) at w
    omega
  have q(x:Nat)(hx:x∈V):chargeG r x≤deg M x+internal M x:=by
    have w:chargeG r x≤deg M x+internal M x+2*chargeG g x:=(point _ _ s x hx (lo x hx)).1
    rw [qg x hx] at w; omega
  have xeq:total V (chargeG r)=total V (fun x=>deg M x+internal M x):=by
    rw [add,handshake,←both (internal M),B,C]
    change Q (on r)=2*delta r g+_
    omega
  refine ⟨B,?_⟩
  intro x hx
  have E:=eqPoint _ _ q xeq x hx
  obtain ⟨c,w⟩:=(point g r s x hx (lo x hx)).2 (qg x hx) E
  exact ⟨c,fun l=>Path92.price _ _ f k b o s zero (by omega) (by omega) x hx l (w l)⟩
#print axioms tight
end Pop92
