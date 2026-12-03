import Std

namespace Core75

set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
abbrev Axis := Fin 8
abbrev Graph := Nat → Bool
def axes := List.finRange 8
def step (x : Nat) (a : Axis) := x ^^^ 2^a.val
def addr (x : Nat) (a : Axis) := 8*min x (step x a)+a.val
def on (g : Graph) (x : Nat) (a : Axis) := g (addr x a)
def free (g : Graph) : Prop := ∀ x<256, ∀ i j : Axis, i≠j →
  ¬(on g x i=true ∧ on g x j=true ∧ on g (step x i) j=true ∧ on g (step x j) i=true)
def total (xs : List α) (f : α→Nat) := (xs.map f).sum
def deg (g : Graph) (x : Nat) := total axes fun i=>(on g x i).toNat
theorem totalCong (l : List α) (f g : α→Nat) (eq : ∀ x∈l,f x=g x) :
    total l f=total l g := congrArg List.sum (List.map_congr_left eq)
theorem totalLe (l : List α) (f g : α→Nat) (le : ∀ x∈l,f x≤g x) :
    total l f≤total l g := by
  induction l with
  | nil=>exact Nat.le_refl _
  | cons x xs ih=>
    have a:=le x (by simp); have b:=ih (fun r hr=>le r (by simp [hr]))
    change f x+total xs f≤g x+total xs g
    omega
theorem add (l : List α) (f g : α→Nat) :
    total l (fun x=>f x+g x)=total l f+total l g := by
  induction l with
  | nil=>rfl
  | cons x xs ih=>simp only [total,List.map_cons,List.sum_cons] at ih ⊢;omega
theorem scale (l : List α) (a : Nat) (f : α→Nat) :
    total l (fun x=>a*f x)=a*total l f := by
  induction l with
  | nil=>simp [total]
  | cons x xs ih=>simp only [total,List.map_cons,List.sum_cons,Nat.mul_add] at ih ⊢;omega
theorem const (l : List α) (a : Nat) : total l (fun _=>a)=l.length*a := by
  induction l with
  | nil=>simp [total]
  | cons x xs ih=>simp only [total,List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul] at ih ⊢;omega
theorem swapTotals (l : List α) (m : List β) (f : α→β→Nat) :
    total l (fun x=>total m (f x))=total m (fun y=>total l (fun x=>f x y)) := by
  induction l with
  | nil=>change 0=total m (fun _=>0);simp [const]
  | cons a t ih=>
    change total m (f a)+total t _=total m (fun y=> f a y+total t (fun x=>f x y))
    rw [add,ih]

def V:=List.range 256
def edgeCount (g : Graph) := total axes fun i=>
  total (V.filter (fun x=> !x.testBit i.val)) (fun x=>(on g x i).toNat)

theorem twice (x : Nat) (i : Axis) : step (step x i) i=x := by
  simp [step,Nat.xor_assoc]
theorem commute (x : Nat) (a b : Axis) : step (step x a) b=step (step x b) a := by
  simp only [step,Nat.xor_assoc]; rw [Nat.xor_comm (2^a.val)]
theorem small (x : Nat) (k : Axis) (hx : x∈V) : step x k∈V := by
  have t : ∀ k : Axis, 2^k.val < 2^8 :=by decide +kernel
  have u : x<2^8:=by simpa [V] using hx
  exact List.mem_range.mpr (Nat.xor_lt_two_pow u (t k))
theorem same (g : Graph) (x : Nat) (k : Axis) : on g (step x k) k=on g x k:=by
  simp [on,addr,twice,Nat.min_comm]
theorem pick (l : List α) [DecidableEq α] (nd : l.Nodup) (x : α) (f : α→Nat) :
    total l (fun y=>if y=x then f y else 0) = if x∈l then f x else 0 :=by
  induction l with
  | nil=>simp [total]
  | cons a l ih=>
    have z:=List.nodup_cons.mp nd
    change (if a=x then f a else 0)+total l _=_
    rw [ih z.2]
    by_cases e:a=x
    · subst a;simp [z.1]
    · simp [e,Ne.symm e]

theorem repeatSum (f : Nat→Nat) (a : Axis) :
    total V (fun x=>f (step x a))=total V f:=by
  have hit (x y : Nat) : (y=step x a)=(x=step y a):=by
    apply propext
    constructor <;> intro e <;> rw [e,twice]
  let F:=fun x y=>if y=step x a then f y else 0
  have p : total V (fun x=>total V (F x))=total V (fun x=>f (step x a)):=by
    apply totalCong;intro x hx
    unfold F
    rw [pick V List.nodup_range,if_pos (small x a hx)]
  rw [←p,swapTotals]
  apply totalCong;intro y hy
  have eq : (fun x=>F x y)=(fun x=>if x=step y a then f y else 0):=by
    funext x; unfold F; simp only [hit x y]
  rw [eq,pick V List.nodup_range,if_pos (small y a hy)]

theorem filtered (xs : List α) (p : α→Bool) (f : α→Nat) :
    total (xs.filter p) f=total xs (fun x=>if p x then f x else 0) :=by
  induction xs with
  | nil=>rfl
  | cons a l ih=>cases h:p a <;> simp [total,h] at * <;> omega

theorem handshake (g : Graph) : total V (deg g)=2*edgeCount g:=by
  unfold edgeCount deg
  rw [swapTotals,←scale]
  apply totalCong;intro k _
  rw [filtered]
  let f:=fun x=>if !x.testBit k.val then (on g x k).toNat else 0
  change _=2*total V f
  have a:=repeatSum f k
  have z : total V (fun x=>(on g x k).toNat)=total V f+total V (fun x=>f (step x k)):=by
    rw [←add];apply totalCong;intro x _
    have e:(step x k).testBit k.val= !(x.testBit k.val):=by
      simp [step,Nat.testBit_xor,Nat.testBit_two_pow]
    cases b:x.testBit k.val <;> simp [f,b,e,same]
  omega
end Core75
