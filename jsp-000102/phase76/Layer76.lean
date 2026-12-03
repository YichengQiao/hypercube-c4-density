import Tight76
namespace Problem76.Instance
open Core75 Fold75 Degree75 Repair75 Edge76 Budget76 Charges76
set_option maxHeartbeats 1000000

def color (k:Axis)(x:Nat):=x.testBit k.val
theorem along (k:Axis)(x:Nat)(i:Axis)(ne:i≠k):color k (step x i)=color k x:=Edge76.stay _ _ _ ne
theorem keyColor (x:Nat)(k i:Axis)(ne:i≠k):color k (slot x i).2=color k x:=by
  cases z:x.testBit i.val <;>simp [slot,z,along _ _ _ ne]
theorem tint (p:Instance)(c:p.cut x i)(t:p.paid x i e):color p.k e.2=color p.k x:=by
  obtain ⟨b,u,y⟩:=t
  have z:=p.aimed x i b
  rw [←y] at z
  rcases z with z|z|z
  · rw [z,keyColor _ _ _ u.2.1]
  · rw [z,keyColor _ _ _ u.2.1,along _ _ _ c.2.1]
  · rw [z,keyColor _ _ _ c.2.1,along _ _ _ u.2.1]

theorem someArm (p:Instance)(n:0<p.arms x i):∃ b,p.overlap x i b:=by
  apply Classical.byContradiction
  intro no
  have e:p.hit x i=(fun _=>0):=by
    funext j;have h:¬p.overlap x i j:=fun t=>no ⟨j,t⟩
    simp [hit,h]
  simp [arms,e,const]at n

theorem shade (p:Instance)(c:p.cut x i)(d:p.cut y j)(n:disjoint x i y j)(pos:0<p.a):
    color p.k x=color p.k y:=by
  obtain ⟨_,u,v,_⟩:=p.separated c d n
  obtain ⟨b,w⟩:=p.someArm (show 0<p.arms x i by rw [u.1.2];exact pos)
  let key:=p.payer x i b
  have t:=p.tint c (show p.paid x i key from ⟨b,w,rfl⟩)
  exact t.symm.trans (p.tint d ((p.pays d).2 v.1.2 key (p.buys c w)))

theorem far (p:Instance)(c:p.cut x i)(d:p.cut y j)(n:disjoint x i y j)(pos:0<p.a)
    (z:Nat)(v:z∈V)(near:color p.k z=color p.k x):normal p.E (step z p.k):=by
  have t:=p.shade c d n pos
  have a:color p.k (step z p.k)≠color p.k x:=by
    change (step z p.k).testBit p.k.val≠_
    rw [bit,←near]
    unfold color;cases z.testBit p.k.val <;>decide
  have m:step z p.k∉four x i y j:=by
    simp only [four,List.mem_cons,List.not_mem_nil,or_false]
    intro e;apply a
    rcases e with e|e|e|e
    · rw [e]
    · rw [e,along _ _ _ c.2.1]
    · rw [e,←t]
    · rw [e,along _ _ _ d.2.1,←t]
  have f:Q p.E=total (four x i y j) (q p.E):=(p.separated c d n).2.2.2
  exact clean p.E _ (nodup n) (p.legal c d) (Nat.le_of_eq f) _ (small _ _ v) m

theorem gap (p:Instance)(u:p.sharp x i)(c:p.E x p.k=true):p.E (step x i) p.k=false:=by
  have z:=u.1
  cases t:p.E (step x i) p.k <;>simp_all [cross]

theorem other (p:Instance)(u:p.detail x i)(a:p.a=1) (b:p.overlap x i j)
    (l:Axis)(lk:l≠p.k)(li:l≠i)(lj:l≠j):p.E x l≠p.E (step x i) l:=by
  have t:=Sites75.one axes Sites75.nodup l (Sites75.member l) (p.hole x i)
  have v:=Sites75.pair axes Sites75.nodup l j (Sites75.member l) (Sites75.member j) lj (p.hit x i)
  change _≤p.nils x i at t
  change _≤p.arms x i at v
  rw [u.2.1]at t
  have h:p.hit x i j=1:=by simp [hit,b]
  rw [h,u.1.2,a]at v
  cases m:p.E x l <;> cases z:p.E (step x i) l <;>simp [hit,hole,overlap,m,z,li,lk]at *

theorem inBuy (p:Instance)(x:Nat)(hx:x∈V)(b:Axis)(on:p.R x b=true):p.buy (slot x b):=
  ⟨good _ _ hx,(get _ _ _).trans on⟩
theorem ground (p:Instance)(w:p.tight)(x:Nat)(hx:x∈V)(b:Axis)
    (on:p.R x b=true):p.E x p.k=true:=by
  have z:=p.paidTT w _ (p.inBuy _ hx b on)
  rw [tt]at z
  exact (Bool.and_eq_true_iff.mp z).1
end Problem76.Instance
