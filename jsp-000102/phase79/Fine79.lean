import Tight79
namespace Fine79
open Core75 Bound75 Shared78 Inside79 Charge79
open Pivot79 (switch)
set_option maxHeartbeats 1400000
set_option maxRecDepth 6000
theorem saturated (l:List α)(f h:α→Nat)(pt:∀x∈l,f x≤h x)
    (eq:total l h≤total l f):∀x∈l,f x=h x:=by
  induction l with
  | nil=>simp
  | cons a l ih=>
    have e:=pt a (by simp)
    have q:∀x∈l,f x≤h x:=fun x hx=>pt x (List.mem_cons_of_mem _ hx)
    have w:=totalLe _ _ _ q
    change h a+total l h≤f a+total l f at eq
    intro x m
    rcases List.mem_cons.mp m with m|m
    · subst x;omega
    exact ih q (by omega) x m
theorem points (f h:Axis→Nat→Nat)(pt:∀a x,x∈V→f a x≤h a x)
    (eq:sum h≤sum f)(a:Axis)(x:Nat)(hx:x∈V):f a x=h a x:=by
  have q:=saturated axes _ _ (fun a _=>totalLe V _ _ (pt a)) eq a (Sites75.member a)
  exact saturated V _ _ (pt a) (Nat.le_of_eq q.symm) x hx
theorem exact (g H r s t:Graph)(p q w:Mark)(i j k:Axis)
    (ij:i≠j)(ik:i≠k)(jk:j≠k)(d:Tight79.Precise i j k g r s t H p q w)
    (tie:distance g r+distance g s+distance g t=30)
    (a:Axis)(x:Nat)(hx:x∈V):
    let m:=unite p q w
    let T:=D g r a x+D g s a x+D g t a x
    D g H a x+D g (switch H p) a x+D g (switch H q) a x+D g (switch H w) a x+N m a x
      = 2*T+2*twiceIn m a x+2*K m i j k a x:=by
  have v:=Budget79.tally g H r s t p q w i j k ij ik jk d.ex (Positive79.recover _ _ _ _ d.fit1)
    (Positive79.recover _ _ _ _ d.fit2) (Positive79.recover _ _ _ _ d.fit3)
  refine points _ _ (fun a x hx=>(v a x hx).1) ?_ a x hx
  simp only [plus,Charge79.times,totalD,totalN,d.h0,d.h1,d.h2,d.h3,d.internal]
  have f:=totalK (unite p q w) i j k
  omega
theorem role : ∀x y z u v w a b c d:Bool,
    exclusive x y z → exclusive u v w → exclusive a b c →
    let l:=x || y || z
    let r:=u || v || w
    let n:=l.toNat+r.toNat
    let e:=(l && r).toNat
    let k:=if a || b || c then n else 0
    let X:=move d x u
    let Y:=move d y v
    let Z:=move d z w
    let h:=(if a then 0 else X)+(if b then 0 else Y)+(if c then 0 else Z)
    2*h+2*e+2*k≤d.toNat+X+Y+Z+n →
      (a=false ∧ b=false ∧ c=false →
         (n=0 → d=false) ∧ (n=2 → d=((x^^u)||(y^^v)||(z^^w)))) ∧
      (a=true ∨ b=true ∨ c=true → n≤1 ∧
         (n=1 → d=(!( (a && (x^^u)) || (b && (y^^v)) || (c && (z^^w)) )))):=by decide +kernel
theorem localRule (g H r s t:Graph)(p q w:Mark)(i j k:Axis)
    (ij:i≠j)(ik:i≠k)(jk:j≠k)(d:Tight79.Precise i j k g r s t H p q w)
    (tie:distance g r+distance g s+distance g t=30)
    (a:Axis)(x:Nat)(hx:x∈V):
    let m:=unite p q w
    let n:=N m a x
    let b:=diff g H x a
    (a≠i ∧ a≠j ∧ a≠k → (n=0 → b=false) ∧ (n=2 → b=(slope p x a||slope q x a||slope w x a))) ∧
    (a=i ∨ a=j ∨ a=k → n≤1 ∧
      (n=1 → b=(!( (decide (a=i) && slope p x a) ||
                   (decide (a=j) && slope q x a) || (decide (a=k) && slope w x a) )))):=by
  have r0:=Positive79.recover _ _ _ _ d.fit1
  have s0:=Positive79.recover _ _ _ _ d.fit2
  have t0:=Positive79.recover _ _ _ _ d.fit3
  have ex:exclusive (decide (a=i)) (decide (a=j)) (decide (a=k)):=by
    by_cases u:a=i
    · simp [exclusive,u,ij,ik]
    by_cases v:a=j
    · simp [exclusive,v,Ne.symm ij,jk]
    by_cases y:a=k
    · simp [exclusive,y,Ne.symm ik,Ne.symm jk]
    simp [exclusive,u,v,y]
  let m:=unite p q w
  have key:(if decide (a=i) || decide (a=j) || decide (a=k) then N m a x else 0)=K m i j k a x:=by
    simp [K,or_assoc]
  have e:=role _ _ _ _ _ _ _ _ _ (diff g H x a) (d.ex x hx) (d.ex _ (small x a hx)) ex
  dsimp only at e
  rw [←Budget79.cost,←Budget79.cost,←Budget79.cost] at e
  let B:=(if decide (a=i) then 0 else D g (switch H p) a x)+
         (if decide (a=j) then 0 else D g (switch H q) a x)+
         (if decide (a=k) then 0 else D g (switch H w) a x)
  let z:=if decide (a=i) || decide (a=j) || decide (a=k) then N m a x else 0
  have h:B≤D g r a x+D g s a x+D g t a x:=Nat.add_le_add
    (Nat.add_le_add (Budget79.limit g H r p i a x hx r0) (Budget79.limit g H s q j a x hx s0))
    (Budget79.limit g H t w k a x hx t0)
  have z0:=exact g H r s t p q w i j k ij ik jk d tie a x hx
  dsimp only at z0
  have rev:2*B+2*twiceIn m a x+2*z ≤
      D g H a x+D g (switch H p) a x+D g (switch H q) a x+D g (switch H w) a x+N m a x:=by
    unfold z;rw [key];unfold m;omega
  have fin:=e rev
  constructor
  · intro h
    exact fin.1 ⟨by simp [h.1],by simp [h.2.1],by simp [h.2.2]⟩
  · intro h
    exact fin.2 (by simpa only [decide_eq_true_eq] using h)
#print axioms localRule
end Fine79
