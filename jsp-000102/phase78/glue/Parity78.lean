import PairBase78
namespace PairBase78
open Core75 Fold75 Degree75 Repair75 Bound75 Shared78
set_option maxHeartbeats 800000
def half (f:Nat→Nat)(i:Axis)(x:Nat):=if !x.testBit i.val then f x else 0
theorem double (f:Nat→Nat)(i:Axis)(h:∀x,f (step x i)=f x):
    total V f=2*total V (half f i):=by
  have key(x:Nat):f x=half f i x+half f i (step x i):=by
    simp only [half,Edge76.bit,h]
    cases x.testBit i.val <;>simp
  have w:=totalCong V _ _ (fun x _=>key x)
  rw [add,repeatSum (half f i) i]at w
  omega
theorem four (f:Nat→Nat)(i j:Axis)(ne:i≠j)(a:∀x,f (step x i)=f x)
    (b:∀x,f (step x j)=f x):∃w,total V f=4*w:=by
  have u:=double f i a
  have v:=double (half f i) j (by intro x;simp [half,Edge76.stay x j i (Ne.symm ne),b])
  exact ⟨total V (half (half f i) j), by omega⟩
theorem dc (g:Graph)(i:Axis):dir (on g) i=2*col g i:=by
  unfold dir col Edge76.lower;rw [filtered]
  exact double (fun x=>(on g x i).toNat) i (fun x=>by simp [same])
def m (g:Graph)(i j:Axis)(x:Nat):=(on g x i).toNat+(on g (step x j) i).toNat+
  (on g x j).toNat+(on g (step x i) j).toNat
theorem commonParity (g:Graph)(i j:Axis)(ne:i≠j)
    (odd:∀x∈V,even (shape (on g) i j x)=false): col g i%2=col g j%2:=by
  let f:=fun x => m g i j x / 2
  have a(x:Nat):f (step x i)=f x:=by
    simp only [f,m,commute x i j,twice,same]
    omega
  have b(x:Nat):f (step x j)=f x:=by
    simp only [f,m,commute x j i,twice,same]
    omega
  obtain ⟨w,size⟩:=four f i j ne a b
  have key:∀a b c d:Bool,even (a,b,c,d)=false →
      let y:=a.toNat+b.toNat+c.toNat+d.toNat; y=1+2*(y/2):=by decide +kernel
  have p(x:Nat)(hx:x∈V):m g i j x=1+2*f x:=key _ _ _ _ (odd _ hx)
  have u:=totalCong V _ _ p
  rw [add,const,vLen,scale,size] at u
  unfold m at u
  simp only [add] at u
  rw [repeatSum (fun x=>(on g x i).toNat) j,repeatSum (fun x=>(on g x j).toNat) i] at u
  change dir (on g) i+dir (on g) i+dir (on g) j+dir (on g) j=_ at u
  rw [dc,dc] at u;omega

theorem oddSame (g:Graph)(k:Axis)(ho:oddShores g k)(i j:Axis)(ik:i≠k)(jk:j≠k):
    col g i%2=col g j%2:=by
  by_cases ne:i=j
  · rw [ne]
  exact commonParity g i j ne (fun x hx=>ho x (List.mem_range.mp hx) i j ne ik jk)

theorem equalCol (g h:Graph)(i:Axis)
    (e:total (Edge76.lower i) (fun x=>(diff g h x i).toNat)=0):col g i=col h i:=by
  have key:∀a b:Bool,a.toNat≤b.toNat+(a ^^ b).toNat ∧ b.toNat≤a.toNat+(a ^^ b).toNat:=by decide +kernel
  have u:=totalLe (Edge76.lower i) _ _ (fun x _=>(key (on g x i) (on h x i)).1)
  have v:=totalLe (Edge76.lower i) _ _ (fun x _=>(key (on g x i) (on h x i)).2)
  unfold diff at e
  rw [add,e] at u v
  unfold col;omega

theorem necessary (g h:Graph)(i j:Axis)(ne:i≠j)(ho:oddShores h i):
    minority g i j≤part (common i j) (diff g h):=by
  let v:=1-(col h j%2)
  have ult:v≤1:=by unfold v;omega
  have hlow:minority g i j≤polarity g i j v:=by
    unfold minority
    by_cases t:v=0
    · rw [t];omega
    · rw [show v=1 by omega];omega
  apply Nat.le_trans hlow
  unfold polarity part
  apply totalLe;intro a ha
  have sym:=oddSame h i ho a j ((memCommon _ _ _).mp ha).1 (Ne.symm ne)
  split
  · by_cases z:total (Edge76.lower a) (fun x=>(diff g h x a).toNat)=0
    · have e:=equalCol g h a z;unfold v at *;omega
    · omega
  · exact Nat.zero_le _
#print axioms necessary
end PairBase78
