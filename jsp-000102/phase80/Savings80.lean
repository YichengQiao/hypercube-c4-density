import Project80
namespace Savings80
open Core75 Fold75 Bound75 Repair75 Shared78 Columns79 Inside79 Project80
open BaseTri78 (single)
set_option maxHeartbeats 800000
set_option maxRecDepth 5000
def hits (g H:Graph)(i:Axis)(f:Mark):=part (plane i) (both (diff g H) (slope f))
def links (i:Axis)(f:Mark):=part (plane i) (inside f)
theorem perColumn (g H:Graph)(a:Axis)(f:Mark):
    single (both (diff g H) (slope f)) a≤min (colCost g H a) (volume f):=by
  have test:∀a b:Bool,(a&&b).toNat≤a.toNat ∧ (a&&b).toNat≤b.toNat:=by decide +kernel
  have x:=totalLe (Edge76.lower a) _ _ (fun y _=>(test (diff g H y a) (slope f y a)).1)
  have z:=totalLe (Edge76.lower a) _ _ (fun y _=>(test (diff g H y a) (slope f y a)).2)
  have b:=slopeLe f a
  unfold single colCost both BaseTri78.single
  omega
structure Price (g H r:Graph)(i:Axis)(f:Mark):Prop where
  cut:potential i i (diff H r) f
  small:volume f≤6
  tariff:14*volume f≤3*(distance g H-colCost g H i+distance g r)
  cap:links i f≤Gauge78.E (volume f)
  saved:distance g H≤distance g r+colCost g H i+volume f
  rate:distance g r+2*hits g H i f+2*links i f+colCost g H i=distance g H+7*volume f
  slots:hits g H i f≤total (plane i) (fun a=>min (colCost g H a) (volume f))
  harm:hits g H i f+colCost g H i≤distance g H
theorem price (g H r:Graph)(i:Axis)(ho:allOdd H)
    (closest:∀h,allOdd h→distance g H≤distance g h)
    (ok:oddShores r i)(keep:agrees g r i)
    (cap:distance g H-colCost g H i+distance g r≤29):
    ∃f,Price g H r i f:=by
  let l:=plane i
  have oh:oddShores H i:=fun x hx a b ne _ _=>ho x (List.mem_range.mpr hx) a b ne
  obtain ⟨w,hw⟩:=discrepancy H r i i oh ok
  have u:part l (diff g H)+colCost g H i=distance g H:=parts g H i
  have v:part l (diff g r)=distance g r:=by
    have e:=parts g r i
    have m:colCost g r i=0:=BaseTri78.kept g r i keep
    rw [m,Nat.add_zero] at e;exact e
  have t:=triangle H r g l
  have a:part l (diff H r)=part l (slope w):=eqC _ _ _ _ hw
  let f:=Boundary80.select l w
  have e:potential i i (diff H r) f:=fun x hx y hy=>
    (hw x hx y hy).trans (Boundary80.stable l w y hy x)
  have n:l.length=7:=seven i
  have size:14*volume f≤3*part l (slope w):=Boundary80.short l (Sites75.nodup.filter _) n w (by omega)
  have q:volume f≤6:=by omega
  have c:=closest _ (Pivot79.oddSwitch H f ho)
  have pr:=toward i g H r f e
  have h:=charge l g H r f e
  have m:=measure f l
  rw [n] at m
  have z:hits g H i f≤total (plane i) (fun a=>min (colCost g H a) (volume f)):=
    totalLe _ _ _ (fun a _=>perColumn g H a f)
  have y:total (plane i) (fun a=>min (colCost g H a) (volume f))≤part l (diff g H):=
    totalLe _ _ _ (fun a _=>Nat.min_le_left (colCost g H a) (volume f))
  refine ⟨f,e,q,by omega,inner _ _ (by omega),by omega,?_,z,by omega⟩
  unfold hits links;unfold l at h m u v
  omega
#print axioms price
end Savings80
