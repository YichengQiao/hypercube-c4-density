import BaseTri78
import Sharp76
namespace Triple78
open Core75 Fold75 Bound75 Repair75 Shared78 BaseTri78
open Refine78 (p)
set_option maxRecDepth 6200
set_option maxHeartbeats 2100000
theorem algebra (u v w:Nat)(a:u≤8)(b:v≤8)(c:w≤8)(cap:require u+require v+require w≤56):
    3*u+v+w<p u+4 ∨ u+3*v+w<p v+4 ∨ u+v+3*w<p w+4:=by
  have f:∀x y z:Fin 9,let u:=x.val;let v:=y.val;let w:=z.val
      require u+require v+require w≤56 →
      3*u+v+w<p u+4 ∨ u+3*v+w<p v+4 ∨ u+v+3*w<p w+4:=by decide +kernel
  exact f ⟨u,by omega⟩ ⟨v,by omega⟩ ⟨w,by omega⟩ cap
theorem outsideOrder (i j k:Axis)(g r:Graph):
    outside j k i g r=outside i j k g r ∧ outside i k j g r=outside i j k g r:=by
  unfold outside;omega
theorem budget (i j k:Axis)(ne:i≠j)(ik:i≠k)(jk:j≠k)(g r s t:Graph)
    (u v w:Nat)(a:Link i j k g r s u)(b:Link i k j g r t v)(c:Link j k i g s t w):
    29≤distance g r+distance g s+distance g t:=by
  have r1:=restore i j k ne (Ne.symm ik) (Ne.symm jk) g r
  have s1:=restore i j k ne (Ne.symm ik) (Ne.symm jk) g s
  have t1:=restore i j k ne (Ne.symm ik) (Ne.symm jk) g t
  obtain ⟨u0,u1,u2,u3,u4⟩:=a
  obtain ⟨v0,v1,v2,v3,v4⟩:=b
  obtain ⟨w0,w1,w2,w3,w4⟩:=c
  rw [(outsideOrder i j k g r).2,(outsideOrder i j k g t).2] at v4
  rw [(outsideOrder i j k g s).1,(outsideOrder i j k g t).1] at w4
  by_cases h:29≤distance g r+distance g s+distance g t
  · exact h
  have a:outside i j k g r+2≤u+v:=by omega
  have b:outside i j k g s+2≤u+w:=by omega
  have c:outside i j k g t+2≤v+w:=by omega
  have d:=algebra u v w u0 v0 w0 (by omega)
  omega
def fixes (g r:Graph)(i:Axis):=agrees g r i ∧ oddShores r i
theorem three (g r s t:Graph)(sq:free g)(big:683≤edgeCount g)
    (prior:∀h,allOdd h→15≤distance g h)
    (i j k:Axis)(ij:i≠j)(ik:i≠k)(jk:j≠k)
    (a:fixes g r i)(b:fixes g s j)(c:fixes g t k):
    29≤distance g r+distance g s+distance g t:=by
  have low(x:Graph)(i:Axis)(h:fixes g x i):3≤distance g x:=by
    have z:=Sharp76.threeDeletions g x sq big i h.1 h.2
    unfold distance;omega
  have a0:=low r i a;have b0:=low s j b;have c0:=low t k c
  by_cases h:29≤distance g r+distance g s+distance g t
  · exact h
  obtain ⟨u,hu⟩:=link i j k ij (Ne.symm ik) (Ne.symm jk) g r s sq big prior a.2 b.2 a.1 b.1 (by omega)
  obtain ⟨v,hv⟩:=link i k j ik (Ne.symm ij) jk g r t sq big prior a.2 c.2 a.1 c.1 (by omega)
  obtain ⟨w,hw⟩:=link j k i jk ij ik g s t sq big prior b.2 c.2 b.1 c.1 (by omega)
  exact budget i j k ij ik jk g r s t u v w hu hv hw
#print axioms three
end Triple78
