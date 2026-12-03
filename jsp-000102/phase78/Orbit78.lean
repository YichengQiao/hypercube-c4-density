import Common78
namespace Orbit78
open Core75 Degree75 Shared78
set_option maxHeartbeats 650000
set_option maxRecDepth 4800
def walk :List Axis→(Nat→Nat)→Nat→Nat
  | [],w,x=>w x
  | a::l,w,x=>walk l w x+walk l w (step x a)

theorem shift (l:List Axis)(w:Nat→Nat)(x:Nat)(a:Axis):
    walk l (fun y=>w (step y a)) x=walk l w (step x a):=by
  induction l generalizing x with
  | nil=>rfl
  | cons b l ih=>simp only [walk,ih,commute x b a]
theorem invariant (l:List Axis)(w:Nat→Nat)(x:Nat)(a:Axis)(h:a∈l):
    walk l w (step x a)=walk l w x:=by
  induction l generalizing x with
  | nil=>simp at h
  | cons b l ih=>
    rcases List.mem_cons.mp h with e|e
    · subst b;simp only [walk,twice];omega
    simp only [walk,commute x a b,ih _ e]

theorem uniform (l:List Axis)(u x:Nat):walk l (fun _=>u) x=2^l.length*u:=by
  induction l generalizing x with
  | nil=>simp [walk]
  | cons _ _ ih=>simp only [walk,ih,List.length_cons,Nat.pow_succ,Nat.mul_two,Nat.add_mul]
theorem mix (l:List Axis)(f g:Nat→Nat)(x:Nat):
    walk l (fun y=>f y+g y) x=walk l f x+walk l g x:=by
  induction l generalizing x with
  | nil=>rfl
  | cons _ _ ih=>simp only [walk,ih];omega
theorem mono (l:List Axis)(f g:Nat→Nat)(bound:∀x,f x≤g x)(x:Nat):walk l f x≤walk l g x:=by
  induction l generalizing x with
  | nil=>exact bound x
  | cons _ _ ih=>exact Nat.add_le_add (ih _) (ih _)
theorem act (l:List Axis)(f g:Nat→Nat)(ok:∀x∈V,f x=g x)(x:Nat)(h:x∈V):walk l f x=walk l g x:=by
  induction l generalizing x with
  | nil=>exact ok x h
  | cons a _ ih=>simp only [walk,ih _ h,ih _ (small x a h)]
theorem times (l:List Axis)(f:Nat→Nat):
    total V (walk l f)=2^l.length*total V f:=by
  induction l with
  | nil=>simp [walk]
  | cons a l ih=>
    change total V (fun x=>walk l f x+walk l f (step x a))=_
    rw [add,repeatSum,ih,List.length_cons,Nat.pow_succ,Nat.mul_right_comm,Nat.mul_two]
theorem commuteSum (l:List Axis)(f:Nat→Nat→Nat)(x:Nat):
    walk l (fun w=>total V (fun y=>f y w)) x=total V (fun y=>walk l (f y) x):=by
  induction l generalizing x with
  | nil=>rfl
  | cons a l ih=>simp only [walk,ih,add]
def item (y u x:Nat):=if x=y then u else 0
theorem gap (l:List Axis)(a:Axis)(h:a∉l)(x y u:Nat)(ne:x.testBit a.val≠y.testBit a.val):
    walk l (item y u) x=0:=by
  induction l generalizing x with
  | nil=>simp [walk,item,show x≠y from fun c=>ne (by rw [c])]
  | cons b l ih=>
    have v:a∉l:=fun e=>h (List.mem_cons_of_mem _ e)
    have t:b≠a:=fun e=>h (by simp [e])
    have m:(step x b).testBit a.val≠y.testBit a.val:=by rw [Edge76.stay x b a t];exact ne
    rw [walk,ih v _ ne,ih v _ m]
theorem once (l:List Axis)(nd:l.Nodup)(x y u:Nat):walk l (item y u) x≤u:=by
  induction l generalizing x with
  | nil=>unfold walk item;split <;>omega
  | cons a l ih=>
    obtain ⟨v,n⟩:=List.nodup_cons.mp nd
    by_cases c:x.testBit a.val=y.testBit a.val
    · have m:(step x a).testBit a.val≠y.testBit a.val:=by rw [Edge76.bit,c];simp
      rw [walk,gap l a v _ _ _ m,Nat.add_zero];exact ih n x
    rw [walk,gap l a v _ _ _ c,Nat.zero_add];exact ih n _
theorem limited (l:List Axis)(nd:l.Nodup)(x:Nat)(h:x∈V)(f:Nat→Nat):walk l f x≤total V f:=by
  have un(y:Nat)(v:y∈V):f y=total V (fun t=>item t (f t) y):=by
    simp only [item,eq_comm (a:=y),pick V List.nodup_range,if_pos v]
  rw [act l _ _ un x h,commuteSum l (fun t=>item t (f t))]
  exact totalLe _ _ _ (fun y _=>once l nd x y _)
#print axioms limited
end Orbit78
