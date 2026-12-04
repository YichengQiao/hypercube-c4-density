import Sweep89
namespace Word89
open Core75 Shared78 Repair75 Subset85 Fold75 Slack86 Sweep89
set_option maxRecDepth 8500
set_option maxHeartbeats 30000000
def M (x:Nat):Bool:= Nat.testBit 18347988930056559128807477245274885589491336809643237452292115116455504555192660446498656204423913545924609 x
def A (x:Nat):Bool:= Nat.testBit 4271974075820406056184128638819478409803546750525642654126475222200871225534525010180801168408578 x
theorem count: edgeCount M=7:=by decide +kernel
theorem mass:totalP (Sweep89.bill M A)≤44:=by
  rw [bridge]
  decide +kernel

theorem forbidden (H g:Graph)(o:allOdd H)(gg:edgeCount g=683)
    (u:extras g H=M)(v:extras H g=A):¬free g:=by
  intro f
  have r:delta g H=7:=by rw [delta,u,count]
  have c:totalP (Sweep89.bill (extras g H) (extras H g))≤44:=by rw [u,v];exact mass
  have support (x:Nat)(i j:Axis)(hx:x<256)(ne:i≠j)
    (t:four (Sweep89.bill M A) i j x=1)(b:on A x i=false):on H x i=true:=by
    have e:=saturated H g o f gg r c i j x (List.mem_range.mpr hx)
    rw [u,v,t]at e
    unfold price at e
    rw [if_neg ne] at e
    have l:=o x (List.mem_range.mpr hx) i j ne
    rw [←v]at b
    have k:∀a z c d p q r s:Bool,even (p,q,r,s)=false→
        up (a||p,z||q,c||r,d||s)=1→(a && !p)=false→p=true:=by decide +kernel
    exact k _ _ _ _ _ _ _ _ l e b
  have p:=support 0 2 1 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have q:=support 8 2 1 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have s:=support 0 3 1 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have t:=support 4 3 5 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have l:=o 0 (List.mem_range.mpr (by decide)) 2 3 (by decide)
  change even (on H 0 2,on H 8 2,on H 0 3,on H 4 3)=false at l
  rw [p,q,s,t]at l
  exact Bool.noConfusion l
#print axioms forbidden
end Word89
