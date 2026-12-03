import Stitch78
namespace Shared78
open Core75 Fold75 Bound75 Repair75
set_option maxHeartbeats 900000

theorem commC (i j:Axis):common i j=common j i:=by simp [common,and_comm]
theorem eqC (i j:Axis)(E F:Lab)(p:∀x∈V,∀a∈common i j,E x a=F x a):
    part (common i j) E=part (common i j) F:=by
  apply totalCong;intro a ha;apply totalCong;intro x hx;rw [p x (List.mem_filter.mp hx).1 a ha]
theorem leAll (i j:Axis)(E:Lab): part (common i j) E≤part axes E:=by
  unfold part common;rw [filtered];apply totalLe;intro a _
  split <;>omega
theorem distEq (g h:Graph):part axes (diff g h)=distance g h:=by
  unfold part diff distance delta edgeCount
  rw [←add];apply totalCong;intro a _
  rw [←add];apply totalCong;intro x _
  change (_ ^^ _).toNat=(on h x a && !on g x a).toNat+(on g x a && !on h x a).toNat
  cases on g x a <;>cases on h x a <;>rfl

theorem triangle (r s g:Graph)(L:List Axis):
    part L (diff r s) ≤ part L (diff g r)+part L (diff g s):=by
  unfold part diff
  rw [←add];apply totalLe;intro a _
  rw [←add];apply totalLe;intro x _
  cases on r x a <;>cases on s x a <;>cases on g x a <;>decide

theorem slopeLe (f:Nat→Bool)(j:Axis):
    total (Edge76.lower j) (fun x=>(slope f x j).toNat) ≤ volume f:=by
  let p:=fun x:Nat=>if !x.testBit j.val then (slope f x j).toNat else 0
  unfold Edge76.lower;rw [filtered];change total V p≤volume f
  have h(x:Nat):p x+p (step x j)≤(f x).toNat+(f (step x j)).toNat:=by
    simp only [p,Edge76.bit,slope,twice]
    cases x.testBit j.val <;>cases f x <;>cases f (step x j) <;>decide
  have t:=totalLe V _ _ (fun x _=>h x)
  rw [add,add,repeatSum p j,repeatSum (fun x=>(f x).toNat) j] at t
  unfold volume;omega

def cmp (m:Bool→Bool→Bool)(g h:Graph):Lab:=fun x a=>m (on g x a) (on h x a)
theorem loss (m:Bool→Bool→Bool)(g r s:Graph)(i j:Axis)(f:Nat→Bool):
    part axes (cmp m g (stitch r s j f))+part (common i j) (cmp m g r) ≤
    part axes (cmp m g r)+part axes (cmp m g s)+volume f:=by
  let w:=fun p:Graph=>fun a:Axis=>total (Edge76.lower a) (fun x=>(cmp m g p x a).toNat)
  have one (a:Axis)(ne:a≠j):w (stitch r s j f) a=w s a:=by
    unfold w cmp;simp only [stitched,joined,if_neg ne]
  have two:w (stitch r s j f) j≤w r j+volume f:=by
    have point(x:Nat):(cmp m g (stitch r s j f) x j).toNat ≤
        (cmp m g r x j).toNat + (slope f x j).toNat:=by
      simp only [cmp,stitched,joined,↓reduceIte]
      cases slope f x j
      · simp
      · have t:=Bool.toNat_le (m (on g x j) (on r x j ^^ true))
        simp only [Bool.toNat_true];omega
    have t:=totalLe (Edge76.lower j) _ _ (fun x _=>point x)
    rw [add] at t
    have a:=slopeLe f j
    unfold w;omega
  have point(a:Axis):w (stitch r s j f) a+(if decide (a≠i ∧ a≠j) then w r a else 0)
      ≤ w r a+w s a+(if a=j then volume f else 0):=by
    by_cases eq:a=j
    · subst a;simp;omega
    · rw [one a eq];split <;>omega
  have t:=totalLe axes _ _ (fun a _=>point a)
  simp only [add,pick axes Sites75.nodup,if_pos (Sites75.member j)] at t
  unfold part common;rw [filtered];exact t

theorem cost (g r s:Graph)(i j:Axis)(f:Nat→Bool):
    distance g (stitch r s j f)+part (common i j) (diff g r) ≤ distance g r+distance g s+volume f := by
  have w:=loss Bool.xor g r s i j f
  change part axes (diff g _)+part (common i j) (diff g r)≤part axes (diff g r)+part axes (diff g s)+_ at w
  simpa only [distEq] using w

theorem outCost (g r s:Graph)(i j:Axis)(f:Nat→Bool):
    delta (stitch r s j f) g ≤ delta r g+delta s g+volume f := by
  have w:=loss (fun a b=>a && !b) g r s i j f
  change delta (stitch r s j f) g + _ ≤ delta r g+delta s g+volume f at w
  omega
#print axioms cost
#print axioms outCost
end Shared78
