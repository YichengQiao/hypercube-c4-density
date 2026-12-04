import Mix91
import Pure91
import Subset85
namespace Pay91
open Core75 Fold75 Degree75 Balance75 Bound75 Repair75 Edge76 Budget76
set_option maxHeartbeats 2000000
set_option maxRecDepth 6400
def fee (M A:Graph)(i j:Axis)(x:Nat):Nat:=
    if i≠j ∧ on M x i=true ∧
      (on A (step x j) i=true ∨ on A x j=true ∨ on A (step x i) j=true) then 1 else 0
theorem hit (M A:Graph)(i j:Axis)(x:Nat)(h:x∈V)(p:fee M A i j x=1):
    i≠j ∧ on M x i=true ∧ ∃e,valid e ∧ Problem76.Instance.target x i j e ∧ w A e=1:=by
  unfold fee at p
  split at p
  · rename_i t
    refine ⟨t.1,t.2.1,?_⟩
    rcases t.2.2 with b|b|b
    · exact ⟨slot (step x j) i,good _ _ (small _ _ h),.inr (.inr rfl),by simp [w,get,b]⟩
    · exact ⟨slot x j,good _ _ h,.inl rfl,by simp [w,get,b]⟩
    exact ⟨slot (step x i) j,good _ _ (small _ _ h),.inr (.inl rfl),by simp [w,get,b]⟩
  contradiction
theorem row (M A:Graph)(i:Axis)(x:Nat)(hx:x∈V)(h:edgeCount A≤1):
    total axes (fun j=>fee M A i j x)≤(on M x i).toNat:=by
  have small0(j:Axis):fee M A i j x≤1:=by unfold fee;split<;>omega
  by_cases z:∃j,fee M A i j x=1
  · obtain ⟨b,t⟩:=z
    obtain ⟨ne,yes,e,a,c,r⟩:=hit _ _ _ _ _ hx t
    have point(j:Axis):fee M A i j x≤if j=b then 1 else 0:=by
      have l:=small0 j
      by_cases u:fee M A i j x=1
      · obtain ⟨nj,_,f,v,d,q⟩:=hit _ _ _ _ _ hx u
        have m:e=f:=by
          by_cases m:e=f
          · exact m
          have p:=Edge76.pair e f a v m (w A)
          rw [mass]at p
          omega
        subst f
        have k:=Problem76.Instance.tag x i j b e (Ne.symm nj) (Ne.symm ne) d c
        rw [if_pos k];exact l
      omega
    have v:=totalLe axes _ _ (fun j _=>point j)
    simpa only [pick axes Sites75.nodup,if_pos (Sites75.member _),yes,Bool.toNat_true]using v
  have p(j:Axis):fee M A i j x=0:=by
    have u:=small0 j
    have a:fee M A i j x≠1:=fun h=>z ⟨j,h⟩
    omega
  rw [totalCong axes _ _ (fun j _=>p j),const]
  omega
def priced (a b c d:Bool):Nat:=if a=true ∧ (b=true ∨ c=true ∨ d=true) then 1 else 0
theorem face (g r:Graph)(k a b:Axis)(x:Nat)(hx:x∈V)(ab:a≠b)(ak:a≠k)(bk:b≠k)
    (f:free g)(o:oddShores r k):
    solid (shape (on (Mix91.union g r)) a b x)≤Subset85.four (fee (extras r g) (extras g r)) a b x:=by
  have tab:∀a b c d v w u t:Bool,solid (a,b,c,d)=0→even (v,w,u,t)=false→
    solid (a||v,b||w,c||u,d||t)≤
      priced (a && !v) (w && !b) (u && !c) (t && !d)+
      priced (b && !w) (v && !a) (u && !c) (t && !d)+
      priced (c && !u) (t && !d) (v && !a) (w && !b)+
      priced (d && !t) (u && !c) (v && !a) (w && !b):=by decide +kernel
  have h:=tab _ _ _ _ _ _ _ _ (noSolid g f a b ab x hx) (o x (List.mem_range.mp hx) a b ab ak bk)
  unfold Subset85.four fee
  rw [commute x b a, same (extras g r) (step x a) b,commute x a b,same (extras g r) (step x b) a]
  simp only [ne_eq,ab,Ne.symm ab,not_false_eq_true,true_and,twice,same,extra]
  exact h
theorem cap (g r:Graph)(k:Axis)(f:free g)(o:oddShores r k)(one:delta g r≤1):
    horFaces (on (Mix91.union g r)) k solid≤8*delta r g:=by
  let M:=extras r g
  let A:=extras g r
  have h:horFaces (on (Mix91.union g r)) k solid≤Subset85.totalP (Subset85.four (fee M A)):=by
    apply totalLe;intro i _
    apply totalLe;intro j _
    dsimp only [hor]
    split
    · exact Nat.zero_le _
    rename_i q
    apply totalLe;intro x hx
    exact face g r k i j x hx (fun t=>q (.inr (.inr t))) (fun t=>q (.inl t)) (fun t=>q (.inr (.inl t))) f o
  rw [Subset85.times,Subset85.bridge] at h
  have a:Charge79.sum (fun i x=>total axes fun j=>fee M A i j x)≤Charge79.sum (Exchange85.marked M):=by
    apply totalLe;intro i _
    apply totalLe;intro x hx;exact row _ _ _ _ hx one
  rw [Exchange85.weight] at a
  change _≤2*delta r g at a
  omega
theorem bounds (g r:Graph)(f:free g)(n:683≤edgeCount g)(k:Axis)
    (b:agrees g r k)(o:oddShores r k)(l:delta g r+delta r g≤4):
    let F:=horFaces (on (Mix91.union g r)) k solid
    16≤F ∧ F≤24 ∧ sum (uncharged g r k)=0 ∧ Q (on r)+Q (fold (on r) k)≤16:=by
  obtain ⟨m,a⟩:=Pure91.roles g r f n k b o l
  have t:=cap g r k f o (by omega)
  have c:=Budget76.cost g r f k b o
  have j:=Sectors76.entire r k o
  have v:=Mix91.ledger g r k b o
  unfold waste at c
  dsimp only [Mix91.Y] at j v ⊢
  omega
#print axioms cap
#print axioms bounds
end Pay91
