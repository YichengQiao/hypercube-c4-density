import Sites75
namespace Field76
open Core75 Fold75 Degree75 Bound75 Sites75
set_option maxRecDepth 4800
set_option maxHeartbeats 700000

def H (k:Axis):=axes.filter (fun a=>decide (a≠k))
theorem HM {k a:Axis}:a∈H k ↔ a≠k:=by simp [H,member]
theorem HL (k:Axis):(H k).length=7:=by
  have u:∀ k:Axis,(H k).length=7:=by decide +kernel
  exact u k
theorem HN (k:Axis):(H k).Nodup:=List.filter_sublist.nodup nodup

def degH (E:Lab)(k:Axis)(x:Nat):=total (H k) (fun a=>(E x a).toNat)
def lack (E:Lab)(k:Axis)(x:Nat):=total (H k) (fun a=>(!E x a).toNat)
theorem missing (E:Lab)(k:Axis)(x:Nat):lack E k x+degH E k x=7:=by
  unfold lack degH
  rw [←add]
  have z:=totalCong (H k) (fun a=>(!E x a).toNat+(E x a).toNat)
    (fun _=>1) (by intro a _; dsimp only;cases E x a <;>rfl)
  rw [z,const,HL]
theorem HV (E:Lab)(k:Axis)(x:Nat):degH E k x+(E x k).toNat=atV E x:=by
  have h:=off (fun a=>(E x a).toNat) k
  unfold degH H
  rw [filtered]
  have v:total axes (fun a=>if decide (a≠k) then (E x a).toNat else 0)=skip (fun a=>(E x a).toNat) k:=by
    apply totalCong;intro a _;by_cases c:a=k <;>simp [c]
  rw [v];exact h

def Odd (E:Lab)(k:Axis)(x:Nat):=∀a∈H k,∀b∈H k,a≠b→even (shape E a b x)=false
def value (E:Lab)(k:Axis)(x:Nat)(a:Axis):=
  if E x a then degH E k (step x a) else lack E k (step x a)

theorem field (E:Lab)(k:Axis)(x:Nat)(st:steady E)(odd:Odd E k x):
    total (H k) (value E k x)=28:=by
  let score:=fun a b=>equal (E x a) (E (step x a) b)
  have eq(a:Axis):total (H k) (score a)=value E k x a:=by
    cases c:E x a <;>simp [value,c,degH,lack,score,equal]
  have v(a:Axis)(ha:a∈H k)(b:Axis)(hb:b∈H k):
      score a b+score b a=1+(if b=a then 1 else 0):=by
    by_cases e:b=a
    · subst b;simp [score,equal,st x a]
    have z:∀ p q r t:Bool,even (p,q,r,t)=false → equal p t+equal r q=1:=by decide +kernel
    rw [if_neg e]
    exact z _ _ _ _ (odd a ha b hb (Ne.symm e))
  have m(a:Axis)(ha:a∈H k):total (H k) (score a)+total (H k) (fun b=>score b a)=8:=by
    have t:=totalCong (H k) _ _ (v a ha)
    simpa only [add,const,HL,pick (H k) (HN k),if_pos ha] using t
  have t:=totalCong (H k) _ _ m
  rw [add,const,HL,swapTotals (H k) (H k) (fun a b=>score b a)] at t
  change total (H k) (fun a=>total (H k) (score a))+total (H k) (fun a=>total (H k) (score a))=56 at t
  simp only [eq] at t
  change total (H k) (value E k x)+total (H k) (value E k x)=56 at t
  omega

theorem sublist (f:α→Nat) {a b:List α} (h:a.Sublist b):total a f≤total b f:=by
  induction h with
  | slnil=>exact Nat.le_refl _
  | cons _ _ ih=>simp only [total,List.map_cons,List.sum_cons] at *;omega
  | cons₂ _ _ ih=>simp only [total,List.map_cons,List.sum_cons] at *;omega

def bad (E:Lab)(x:Nat)(d a:Axis):=(!E (step x a) d).toNat
theorem clique (E:Lab)(k:Axis)(x:Nat)(odd:Odd E k x)(i m:Axis)
    (ik:i≠k)(mk:m≠k)(im:i≠m)(S:List Axis)(sub:S.Sublist (H k))
    (side:∀a∈S,a≠i ∧ a≠m ∧ E x a=true):
    2*(total S (bad E x i)+total S (bad E x m)+total S (fun a=>degH E k (step x a)))+
    S.length*S.length≤15*S.length:=by
  let c:=fun a b=>(!E (step x a) b).toNat
  have cov(a:Axis)(ha:a∈S)(b:Axis)(hb:b∈S):
      1 ≤ c a b+c b a+(if b=a then 1 else 0):=by
    by_cases e:b=a
    · rw [if_pos e];omega
    have z:=odd a (sub.subset ha) b (sub.subset hb) (Ne.symm e)
    simp only [shape,(side _ ha).2.2,(side _ hb).2.2] at z
    have t:∀ p q:Bool,even (true,p,true,q)=false → 1≤(!q).toNat+(!p).toNat:=by decide +kernel
    rw [if_neg e];exact t _ _ z
  have n(a:Axis)(ha:a∈S):S.length≤total S (c a)+total S (fun b=>c b a)+1:=by
    have t:=totalLe S _ _ (cov a ha)
    simpa only [const,Nat.mul_one,add,pick S (sub.nodup (HN k)),if_pos ha] using t
  have t:=totalLe S _ _ n
  rw [const,add,add,const,Nat.mul_one,swapTotals S S (fun a b=>c b a)] at t
  change S.length*S.length≤total S (fun a=>total S (c a))+total S (fun a=>total S (c a))+S.length at t
  have row(a:Axis)(_:a∈S):total S (c a)+bad E x i a+bad E x m a+degH E k (step x a)≤7:=by
    let w:=fun b=>if b=i ∨ b=m then 0 else c a b
    have l:=sublist w sub
    have g:total S w=total S (c a):=by
      apply totalCong;intro b hb;simp [w,(side b hb).1,(side b hb).2.1]
    have h(b:Axis):w b+(if b=i then c a b else 0)+(if b=m then c a b else 0)=c a b:=by
      by_cases e:b=i <;>by_cases z:b=m <;>simp_all [w]
    have v:=totalCong (H k) _ _ (fun b _=>h b)
    simp only [add,pick (H k) (HN k),if_pos (HM.mpr ik),if_pos (HM.mpr mk)] at v
    change total (H k) w+bad E x i a+bad E x m a=lack E k (step x a) at v
    have q:=missing E k (step x a)
    omega
  have w:=totalLe S _ _ row
  simp only [add,const] at w
  omega
end Field76

