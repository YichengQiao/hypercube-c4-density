import Cut79
namespace Slice79
open Core75 Shared78 Orbit78 Boundary78
abbrev Mark:=Nat→Bool
def absSize (n a:Nat):=min a (n-a)
def minor (l:List Axis)(f:Mark)(x:Nat):=absSize 32 (ct l f x)
def parity (f g h:Mark)(x:Nat):=f x ^^ g x ^^ h x
def poly (n a b c:Nat)(t:Bool):Prop:=
  if t then n≤a+b+c ∧ a+b≤n+c ∧ a+c≤n+b ∧ b+c≤n+a
  else a+b+c≤2*n ∧ a≤b+c ∧ b≤a+c ∧ c≤a+b
theorem region (l:List Axis)(f g h:Mark)(x:Nat)(hx:x∈V)
    (inv:∀a∈l,∀y∈V,parity f g h (step y a)=parity f g h y):
    poly (2^l.length) (ct l f x) (ct l g x) (ct l h x) (parity f g h x):=by
  induction l generalizing x with
  | nil=>
    simp only [poly,parity,ct,walk]
    cases f x <;>cases g x <;>cases h x <;>decide
  | cons a l ih=>
    have z:=ih x hx (fun b hb=>inv b (List.mem_cons_of_mem _ hb))
    have p:=ih _ (small x a hx) (fun b hb=>inv b (List.mem_cons_of_mem _ hb))
    rw [inv _ (by simp) _ hx] at p
    have w(m:Mark):ct (a::l) m x=ct l m x+ct l m (step x a):=rfl
    simp only [List.length_cons,Nat.pow_succ,w]
    unfold poly at *
    cases e:parity f g h x <;>simp only [e,Bool.false_eq_true,↓reduceIte] at * <;>omega
theorem triangle (l:List Axis)(i j k:Axis)(len:l.length=5)
    (outside:∀a∈l,a≠i∧a≠j∧a≠k)
    (r s t:Graph)(f g h:Mark)
    (a:potential i j (diff r s) f)(b:potential i k (diff r t) g)(c:potential j k (diff s t) h)
    (x:Nat)(hx:x∈V):minor l f x≤minor l g x+minor l h x:=by
  have inv(d:Axis)(hd:d∈l)(y:Nat)(hy:y∈V):parity f g h (step y d)=parity f g h y:=by
    obtain ⟨di,dj,dk⟩:=outside d hd
    have w:=a y hy d ((memCommon _ _ _).mpr ⟨di,dj⟩)
    have u:=b y hy d ((memCommon _ _ _).mpr ⟨di,dk⟩)
    have v:=c y hy d ((memCommon _ _ _).mpr ⟨dj,dk⟩)
    have test:∀p q r f g h F G H:Bool,(p^^q)=(f^^F)→(p^^r)=(g^^G)→(q^^r)=(h^^H)→
       (F^^G^^H)=(f^^g^^h):=by decide +kernel
    exact test _ _ _ _ _ _ _ _ _ w u v
  have h1:=size l f x
  have h2:=size l g x
  have h3:=size l h x
  have v:=region l f g h x hx inv
  rw [len] at v h1 h2 h3
  unfold minor absSize poly at *
  split at v <;>omega
def price (a:Nat):=Price78.p 5 a
theorem prices (a:Nat)(n:a≤32):
    absSize 32 a≤price a ∧ (absSize 32 a≤10 → 2*absSize 32 a≤price a):=by
  have test:∀x:Fin 33,absSize 32 x.val≤price x.val ∧
      (absSize 32 x.val≤10 → 2*absSize 32 x.val≤price x.val):=by decide +kernel
  exact test ⟨a,by omega⟩
set_option maxRecDepth 8000
set_option maxHeartbeats 2000000
theorem chamber (a b:Nat)(ha:a≤32)(hb:b≤32)
    (bad:price a+price b+(a-b)+(b-a)<2*absSize 64 (a+b))
    (cap:price a+price b+(a-b)+(b-a)+absSize 32 a+absSize 32 b<64):
    64≤price a+price b+2*((a-b)+(b-a)):=by
  have test:∀x y:Fin 33,let a:=x.val;let b:=y.val
      price a+price b+(a-b)+(b-a)<2*absSize 64 (a+b) →
      price a+price b+(a-b)+(b-a)+absSize 32 a+absSize 32 b<64 →
      64≤price a+price b+2*((a-b)+(b-a)):=by decide +kernel
  exact test ⟨a,by omega⟩ ⟨b,by omega⟩ bad cap
#print axioms triangle
#print axioms chamber
end Slice79
