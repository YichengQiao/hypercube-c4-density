import Repair75
namespace Sites75
open Core75 Fold75 Degree75 Balance75 Bound75 Repair75
set_option maxHeartbeats 3000000
set_option maxRecDepth 8500

theorem pair (l : List α) [DecidableEq α] (nd:l.Nodup) (x y:α)
    (hx:x∈l) (hy:y∈l) (ne:x≠y) (f:α→Nat): f x+f y≤total l f:=by
  have z:=totalLe l (fun t=>(if t=x then f t else 0)+(if t=y then f t else 0)) f
    (by intro w _;by_cases e:w=x <;>by_cases t:w=y <;>simp_all)
  simpa only [add,pick l nd,if_pos hx,if_pos hy] using z

theorem one (l : List α) [DecidableEq α] (nd:l.Nodup) (x:α)
    (hx:x∈l) (f:α→Nat): f x≤total l f:=by
  have z:=totalLe l (fun t=>if t=x then f t else 0) f
    (by intro w _; by_cases h:w=x <;> simp [h])
  simpa only [pick l nd,if_pos hx] using z

theorem member : ∀ a:Axis,a∈axes :=by decide +kernel
theorem nodup : axes.Nodup :=by decide +kernel

theorem inject (x:Nat) (i j:Axis) (e:step x i=step x j):i=j:=by
  have p:=congrArg (fun t=>x ^^^ t) e
  simp [step,←Nat.xor_assoc] at p
  have q:∀ i j:Axis,2^i.val=2^j.val→i=j:=by decide +kernel
  exact q i j p
theorem stepNe (x:Nat) (i:Axis):x≠step x i:=by
  intro h
  have q:=congrArg (fun t=>t.testBit i.val) h
  cases e:x.testBit i.val <;>simp [step,Nat.testBit_xor,Nat.testBit_two_pow,e] at q

theorem gather (f:Nat→Nat) (x:Nat) (hx:x∈V):
    total axes (fun j=>f (step x j))≤total V f:=by
  let M:=fun (j:Axis) y=>if y=step x j then f y else 0
  have p (j:Axis):total V (M j)=f (step x j):=by
    unfold M;rw [pick V List.nodup_range,if_pos (small x j hx)]
  rw [←totalCong axes _ _ (fun j _=>p j),swapTotals]
  apply totalLe;intro y _
  by_cases hit:∃j,y=step x j
  · obtain ⟨i,e⟩:=hit
    have q(j:Axis):(y=step x j)=(j=i):=by
      apply propext
      exact ⟨fun u=>inject x j i (u.symm.trans e), fun t=>by rw [t];exact e⟩
    simp only [M,q]
    rw [pick axes nodup i,if_pos (member i)]; exact Nat.le_refl _
  · have a(j:Axis):y≠step x j:=fun p=>hit ⟨j,p⟩
    simp [M,a,const]

def skip (f:Axis→Nat) (i:Axis):=total axes fun j=>if j=i then 0 else f j
theorem off (f:Axis→Nat) (i:Axis):skip f i+f i=total axes f:=by
  have e:=pick axes nodup i f
  rw [if_pos (member i)] at e
  unfold skip
  rw [←e,←add];apply totalCong;intro j _;by_cases h:j=i <;>simp [h]

theorem source (g r:Graph) (k:Axis) (keep:agrees g r k) (z:0<delta r g):
    ∃ x∈V,∃ a,a≠k ∧ on g x a=true ∧ on r x a=false:=by
  apply Classical.byContradiction
  intro no
  have p(x:Nat)(hx:x∈V)(a:Axis):on (extras r g) x a=false:=by
    change (on g x a && !on r x a)=false
    cases h:on g x a <;>cases u:on r x a <;>try rfl
    by_cases e:a=k
    · subst a;have t:=keep x hx;simp_all
    · exact (no ⟨x,hx,a,e,h,u⟩).elim
  have empty(a:Axis):dir (on (extras r g)) a=0:=by
    have u:=totalCong V _ (fun _=>0) (fun x hx=>congrArg Bool.toNat (p x hx a))
    simpa only [const,Nat.mul_zero,dir]using u
  have w:totD (on (extras r g))=0:=by
    unfold totD
    rw [show dir (on (extras r g))=(fun _=>0) from funext empty,const]
    simp
  have t:totD (on (extras r g))=2*delta r g:=countG _
  omega

theorem costTwin (E:Lab) (s:steady E) (k a:Axis) (ne:a≠k) (x:Nat) (hx:x∈V):
    4*twin (shape E k a x)≤verFaces E k twin:=by
  have eq:twin (shape E k a (step x a))=twin (shape E k a x):=by
    have u:E (step (step x a) k) a=E (step x k) a:=by rw [commute,s]
    simp only [twin,shape,u,s x a,twice]
    rw [Bool.and_comm (E (step x a) k)]
  have q:=pair V List.nodup_range x (step x a) hx (small x a hx) (stepNe x a)
    (fun y=>twin (shape E k a y))
  rw [eq] at q
  let F:=fun i=>census E k i twin
  change _+_≤F a at q
  have h:=pair axes nodup a k (member a) (member k) ne F
  have b:=verCount F k
  change _≤box (ver k F)
  omega
end Sites75
