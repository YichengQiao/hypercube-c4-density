import Orbit78
namespace Fiber78
open Core75 Degree75 Fold75 Orbit78
set_option maxHeartbeats 700000
set_option maxRecDepth 3900
def weight (b:Bool)(f:Nat→Nat)(x:Nat):=if Sectors76.label x=b then f x else 0
def sum (l:List Axis)(x:Nat)(b:Bool)(f:Nat→Nat):=walk l (weight b f) x
theorem addW (l:List Axis)(x:Nat)(b:Bool)(f g:Nat→Nat):
    sum l x b (fun y=>f y+g y)=sum l x b f+sum l x b g:=by
  unfold sum;rw [←mix];congr 1;funext y;unfold weight;split <;>simp
theorem turned (l:List Axis)(x:Nat)(b:Bool)(f:Nat→Nat)(a:Axis)(ha:a∈l):
    sum l x b (fun y=>f (step y a))=sum l x (!b) f:=by
  unfold sum
  rw [←invariant l (weight (!b) f) x a ha,←shift]
  congr 1;funext y
  unfold weight;rw [Sectors76.other]
  cases Sectors76.label y <;>cases b <;>rfl
theorem whole (l:List Axis)(x:Nat)(f:Nat→Nat):
    sum l x true f+sum l x false f=walk l f x:=by
  unfold sum;rw [←mix];congr 1;funext y;unfold weight;cases Sectors76.label y <;>simp
theorem length (l:List Axis)(x:Nat)(b:Bool)(n:l.length=6):
    sum l x b (fun _=>1)=32:=by
  have ex:∃a,a∈l:=by cases l with
    | nil=>simp at n
    | cons a _=>exact ⟨a,by simp⟩
  obtain ⟨a,ha⟩:=ex
  have s:=turned l x true (fun _=>1) a ha
  have z:=whole l x (fun _=>1)
  rw [uniform,n] at z
  change sum l x true (fun _=>1)=sum l x false (fun _=>1) at s
  cases b <;>omega
theorem factor (l:List Axis)(x:Nat)(b:Bool)(f:Nat→Nat)(m:Nat):
    sum l x b (fun y=>m*f y)=m*sum l x b f:=by
  induction l generalizing x with
  | nil=>simp [sum,weight,walk];split <;>simp
  | cons a l ih=>
    change sum l x b _+sum l (step x a) b _=m*(sum l x b _+sum l (step x a) b _)
    rw [ih,ih,Nat.mul_add]
theorem constant (l:List Axis)(x:Nat)(b:Bool)(n:l.length=6)(m:Nat):
    sum l x b (fun _=>m)=m*32:=by
  simpa only [Nat.mul_one,length _ _ _ n] using factor l x b (fun _=>1) m
theorem congrW (l:List Axis)(x:Nat)(b:Bool)(h:x∈V)(f g:Nat→Nat)(eq:∀y∈V,f y=g y):
    sum l x b f=sum l x b g:=by
  exact act l _ _ (fun y v=>by unfold weight;rw [eq y v]) x h
theorem switch (l:List Axis)(x:Nat)(b:Bool)(n:l.length=6)(k:List Axis)(f:Nat→Axis→Nat):
    sum l x b (fun y=>total k (f y))=total k (fun a=>sum l x b (fun y=>f y a)):=by
  induction k with
  | nil=>exact constant l x b n 0
  | cons a k ih=>
    change sum l x b (fun y=>f y a+total k (f y))=sum l x b (fun y=>f y a)+total k (fun a=>sum l x b (fun y=>f y a))
    rw [addW,ih]
theorem pair (l:List Axis)(n:l.length=6)(g:Graph)(a c:Axis)(ha:a∈l)(hc:c∈l)
    (odd:∀y∈V,even (shape (on g) a c y)=false)(x:Nat)(h:x∈V)(b:Bool):
    sum l x b (fun y=>equal (on g y a) (on g y c))=16:=by
  let f:=fun y=>equal (on g y a) (on g y c)
  have t(y:Nat)(v:y∈V):f y+f (step (step y a) c)=1:=by
    have d:∀u v w z:Bool,even (u,v,w,z)=false→equal u w+equal v z=1:=by decide +kernel
    unfold f;rw [same g (step y a) c,commute y a c,same]
    exact d _ _ _ _ (odd y v)
  have q:=congrW l x b h _ _ t
  rw [addW,turned l x b (fun y=>f (step y c)) a ha,turned l x (!b) f c hc,Bool.not_not,constant _ _ _ n] at q
  change sum l x b f=16;omega
end Fiber78
