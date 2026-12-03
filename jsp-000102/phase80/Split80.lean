import Pair80
namespace Split80
open Core75 Bound75 Shared78 Inside79 Charge79 Local80 Gauge78
open Pivot79 (switch)
set_option maxHeartbeats 1100000
set_option maxRecDepth 5300
def varies (m:Mark)(b:Axis):=0<volume (Square79.side m b true) ∧ 0<volume (Square79.side m b false)
theorem at32 (a b:Nat)(ha:0<a)(hb:0<b)(cap:a+b≤10)
    (h:a+b≤2+E a+E b)(v:5*(a+b)≤17+E (a+b)+E a+E b):a+b≤5:=by
  have test:∀x y:Fin 11,let a:=x.val;let b:=y.val
      0<a→0<b→a+b≤10→a+b≤2+E a+E b→5*(a+b)≤17+E (a+b)+E a+E b →a+b≤5:=by decide +kernel
  exact test ⟨a,by omega⟩ ⟨b,by omega⟩ ha hb cap h v
theorem at31 (a b:Nat)(ha:0<a)(hb:0<b)(cap:a+b≤5)(h:a+b≤1+E a+E b):
    a+b=5 ∧ min a b=1 ∧ E a+E b=4:=by
  have test:∀x y:Fin 6,let a:=x.val;let b:=y.val
      0<a→0<b→a+b≤5→a+b≤1+E a+E b→a+b=5 ∧ min a b=1 ∧ E a+E b=4:=by decide +kernel
  exact test ⟨a,by omega⟩ ⟨b,by omega⟩ ha hb cap h
structure Pendant (g H:Graph)(p q w:Mark)(i j k b:Axis):Prop where
  count:volume (unite p q w)=5
  minority:min (volume (Square79.side (unite p q w) b true))
      (volume (Square79.side (unite p q w) b false))=1
  five:sum (twiceIn (unite p q w))=10
  common:sum (cross (unite p q w) i j k)=8
  odd:allOdd H
  h0:distance g H=15
  h1:distance g (switch H p)=15
  h2:distance g (switch H q)=15
  h3:distance g (switch H w)=15
theorem variation (i j k:Axis)(ij:i≠j)(ik:i≠k)(jk:j≠k)(g r s t H:Graph)(p q w:Mark)
    (d:Positive79.Data i j k g r s t H p q w)(low:Empty79.low g)
    (short:distance g r+distance g s+distance g t≤32)
    (b:Axis)(dist:b=i∨b=j∨b=k)(change0:varies (unite p q w) b):
    volume (unite p q w)≤5 ∧ (distance g r+distance g s+distance g t≤31 →
      Pendant g H p q w i j k b):=by
  have m:=d.localCost
  have z:=Pair80.sums g H r s t p q w i j k ij ik jk d.ex (Positive79.recover _ _ _ _ d.fit1)
    (Positive79.recover _ _ _ _ d.fit2) (Positive79.recover _ _ _ _ d.fit3)
  dsimp only at z
  have v:=totalI (unite p q w) (by omega)
  have eq:=Square79.halves (unite p q w) b
  have bound:=Pair80.split (unite p q w) i j k b dist (by omega)
  have l:=low H d.odd
  have l1:=low _ (Pivot79.oddSwitch H p d.odd)
  have l2:=low _ (Pivot79.oddSwitch H q d.odd)
  have l3:=low _ (Pivot79.oddSwitch H w d.odd)
  obtain ⟨a,c⟩:=change0
  have n:=at32 _ _ a c (by omega) (by omega) (by rw [eq];omega)
  refine ⟨by omega,?_⟩
  intro weak
  obtain ⟨q0,v0,e0⟩:=at31 _ _ a c n (by omega)
  have five:volume (unite p q w)=5:=by omega
  rw [five] at v
  change sum (twiceIn (unite p q w))≤10 at v
  exact ⟨five,v0,by omega,by omega,d.odd,by omega,by omega,by omega,by omega⟩
#print axioms variation
end Split80
