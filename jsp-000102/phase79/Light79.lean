import Shade79
namespace Light79
open Core75 Fold75 Bound75 Repair75 Shared78 Inside79 Charge79 Slot79 Columns79
open PairBase78 (col isA)
set_option maxRecDepth 5300
set_option maxHeartbeats 1200000
theorem hues (g H r s t:Graph)(p q w:Mark)(i j k:Axis)
    (ij:i≠j)(ik:i≠k)(jk:j≠k)(d:Tight79.Precise i j k g r s t H p q w)
    (tie:distance g r+distance g s+distance g t=30)
    (r0:agrees g r i)(s0:agrees g s j)(t0:agrees g t k)
    (h:Axis)(A:isA g h)(u:i≠h)(v:j≠h)(z:k≠h):
    (distance g r+volume p)%2=col H h%2 ∧
    (distance g s+volume q)%2=col H h%2 ∧
    (distance g t+volume w)%2=col H h%2:=by
  let m:=unite p q w
  have cuts:=Fine79.localRule g H r s t p q w i j k ij ik jk d tie
  have ri:rule g H m p i:=by
    intro x hx
    have z:=(cuts i x hx).2 (by simp)
    simpa [ij,ik] using z
  have rB:=fullCost g r H m p i d.fit1 r0 d.h1
    (fun x _ hx=>by simp [m,unite,hx]) ri
  have rj:rule g H m q j:=by
    intro x hx
    have z:=(cuts j x hx).2 (by simp)
    simpa [Ne.symm ij,jk] using z
  have sB:=fullCost g s H m q j d.fit2 s0 d.h2
    (fun x _ hx=>by simp [m,unite,hx]) rj
  have rk:rule g H m w k:=by
    intro x hx
    have z:=(cuts k x hx).2 (by simp)
    simpa [Ne.symm ik,Ne.symm jk] using z
  have tB:=fullCost g t H m w k d.fit3 t0 d.h3
    (fun x _ hx=>by simp [m,unite,hx]) rk
  have p0:=parity g H i
  have q0:=price g H i
  rw [A.2 _ u,allParity H d.odd i h] at p0
  have p1:=parity g H j
  have q1:=price g H j
  rw [A.2 _ v,allParity H d.odd j h] at p1
  have p2:=parity g H k
  have q2:=price g H k
  rw [A.2 _ z,allParity H d.odd k h] at p2
  omega
def shape4 (x y z:Nat):=x+y+z=30 ∧ x≤11 ∧ y≤11 ∧ z≤11 ∧ (x≠10 ∨ y≠10 ∨ z≠10)
theorem profile (i j k:Axis)(ij:i≠j)(ik:i≠k)(jk:j≠k)(g r s t:Graph)
    (ro:oddShores r i)(so:oddShores s j)(to':oddShores t k)
    (r0:agrees g r i)(s0:agrees g s j)(t0:agrees g t k)
    (low:∀h,allOdd h→15≤distance g h)
    (tie:distance g r+distance g s+distance g t=30)
    (h:Axis)(A:isA g h)(u:i≠h)(v:j≠h)(z:k≠h):
    ∃H p q w,Tight79.Precise i j k g r s t H p q w ∧
     ((volume (unite p q w)=4 ∧ shape4 (distance g r) (distance g s) (distance g t)) ∨
      (volume (unite p q w)=5 ∧ distance g r=10 ∧ distance g s=10 ∧ distance g t=10 ∧
         volume p%2=1 ∧ volume q%2=1 ∧ volume w%2=1)):=by
  obtain ⟨H,p,q,w,d⟩:=Tight79.equality _ _ _ ij ik jk _ _ _ _ ro so to' low tie
  refine ⟨H,p,q,w,d,?_⟩
  let l:=Pivot79.outside i j k
  let m:=unite p q w
  have same:(k::l).Perm (common i j):=(Large79.splitAxes _ _ _ ij ik jk).1
  have len:l.length=5:=by
    have e:=same.length_eq
    rw [List.length_cons,Common78.size _ _ ij] at e;omega
  have nd:l.Nodup:=Sites75.nodup.filter _
  have member(a:Axis)(ok:a≠i∧a≠j∧a≠k):a∈l:=by simp [l,Pivot79.outside,Sites75.member,ok]
  have hb:=Rigidity79.forced _ _ _ _ _ _ _ _ _ _ _ ij ik jk d tie r0 s0 t0
  have hs:=hues _ _ _ _ _ _ _ _ _ _ _ ij ik jk d tie r0 s0 t0 h A u v z
  rcases tally l len nd g H d.odd h (member _ ⟨Ne.symm u,Ne.symm v,Ne.symm z⟩) A _ d.shapes hb.2.2.2
    with ⟨four,even0,slots⟩|⟨five,odd⟩
  · have ev:sum (twiceIn m)=8:=by unfold m;rw [d.internal,four]
    obtain ⟨a,light,pos⟩:=Shade79.armLight m h four ev
    have inv:∀x∈V,m (step x a)=m x:=(Square79.square m four ev a pos).2
    have rules:=Fine79.localRule _ _ _ _ _ _ _ _ _ _ _ ij ik jk d tie a
    have cool:a≠i∧a≠j∧a≠k:=by
      have no:a=i ∨ a=j ∨ a=k→False:=fun e=>pos (Shade79.none _ _ (fun x hx=>((rules x hx).2 e).1))
      exact ⟨fun e=>no (.inl e),fun e=>no (.inr (.inl e)),fun e=>no (.inr (.inr e))⟩
    have fee:edits g H a=2:=by rw [price,slots a (member a cool),if_neg light]
    have flag:=Shade79.oddColor g H a p q w fee inv (fun x hx=>(rules x hx).1 cool)
    left;unfold shape4;dsimp only at hb;omega
  right;dsimp only at hb;omega
#print axioms profile
end Light79
