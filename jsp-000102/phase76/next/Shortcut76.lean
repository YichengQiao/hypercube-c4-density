import Sectors76
import Layer76
import Large76
namespace Shortcut76
open Core75 Fold75 Degree75 Edge76 Problem76 Problem76.Instance Sectors76
set_option maxRecDepth 5200
set_option maxHeartbeats 800000

theorem farCharge (p:Instance) (c:p.cut x i)(d:p.cut y j)(n:disjoint x i y j)(a:0<p.a):
    2≤shoreQ p.F p.k (!(color p.k x)):=by
  let s:=color p.k x
  have q:shoreQ p.E p.k (!s)=0:=by
    have t(z:Nat)(hz:z∈shore p.k (!s)):charge (atV p.E z)=0:=by
      obtain ⟨hv,w⟩:=List.mem_filter.mp hz
      have bitZ:z.testBit p.k.val=(!s):=by simpa using w
      have u:color p.k (step z p.k)=color p.k x:=by
        change (step z p.k).testBit p.k.val=s
        rw [Edge76.bit,bitZ,Bool.not_not]
      have b:=p.far c d n a _ (small z p.k hv) u
      rw [twice] at b
      have v:atV p.E z=5∨atV p.E z=6:=by unfold Charges76.normal at b;omega
      rcases v with v|v <;>rw [v] <;>decide
    unfold shoreQ;rw [totalCong _ _ (fun _=>0) t,const];simp
  have v:2≤shoreQ p.E p.k (!s)+shoreQ p.F p.k (!s):=
    (bounds p.r p.k p.odd (!s) false).2.2.2.2
  change 2≤shoreQ p.F p.k (!s)
  omega

theorem disjointImpossible (p:Instance)(c:p.cut x i)(d:p.cut y j)(n:disjoint x i y j)
    (cx:p.E x p.k=true)(dy:p.E y p.k=true)(a:0<p.a):False:=by
  let s:=color p.k x
  have t:2≤shoreQ p.F p.k (!s):=farCharge p c d n a
  have v:shoreQ p.F p.k s+shoreQ p.F p.k (!s)=Q p.F:=splitShore _ _ _
  have l:=p.limit
  have w:Q p.E+2*p.a=6:=(p.separated c d n).1.2
  have atLeast:2≤p.a:=by omega
  obtain ⟨val,m,ij,im,jm,mk,eq,bx,by₁,ix,mx,jy,my⟩:=Actual76.form p c d n cx dy atLeast
  have rev:disjoint y j x i:=
    ⟨Ne.symm n.1,Ne.symm n.2.2.1,Ne.symm n.2.1,Ne.symm n.2.2.2⟩
  have back:step y m=x:=by rw [←eq,twice]
  have u:=Large76.physical p c d n cx dy val ij im jm mk eq bx by₁ ix mx
  have u':=Large76.physical p d c rev dy cx val (Ne.symm ij) jm im mk back by₁ bx jy my
  rw [←eq] at u'
  have o(z:Nat)(hz:z∈V):Field76.Odd p.E p.k z:=by
    intro a ha b hb ne
    exact p.odd z (List.mem_range.mp hz) a b ne (Field76.HM.mp ha) (Field76.HM.mp hb)
  have ax:Terminal276.Ax p.k i j m:=⟨c.2.1,d.2.1,mk,ij,im,jm⟩
  have xlow:atV p.F x=4:=(Terminal276.info ax (same p.r) u u' (o _ c.1) (o _ (small _ p.k c.1))).dx
  have hx:x∈shore p.k s:=List.mem_filter.mpr ⟨c.1,by simp [s,color]⟩
  have q:=Sites75.one (shore p.k s) (List.filter_sublist.nodup List.nodup_range) x hx
      (fun z=>charge (atV p.F z))
  change _≤shoreQ p.F p.k s at q
  rw [xlow,show charge 4=1 by decide] at q
  omega
#print axioms disjointImpossible
end Shortcut76

