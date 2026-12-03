import Integrate78
namespace Shared78
open Core75 Fold75 Bound75 Repair75
set_option maxRecDepth 6800
set_option maxHeartbeats 1300000

theorem sym (h:Graph)(a b:Axis)(x:Nat):
    even (shape (on h) a b x)=even (shape (on h) b a x):=by
  have w:∀p q r s:Bool,even (p,q,r,s)=even (r,s,p,q):=by decide +kernel
  exact w _ _ _ _
theorem alongPlane (h:Graph)(a b:Axis)(x:Nat):
    even (shape (on h) a b (step x a))=even (shape (on h) a b x):=by
  have w:∀p q r s:Bool,even (p,q,r,s)=even (p,q,s,r):=by decide +kernel
  simp only [shape,same,twice,commute x a b]
  exact w _ _ _ _

theorem sides (h:Graph)(i j:Axis)(ne:i≠j)(u:oddShores h i)(v:oddShores h j)
    (x:Nat)(hx:x∈V)(k:Axis):
    even (shape (on h) i j (step x k))=even (shape (on h) i j x):=by
  by_cases a:k=i
  · subst k;exact alongPlane _ _ _ _
  by_cases b:k=j
  · subst k;rw [sym,alongPlane,sym]
  have t:∀p q r s:Bool,even (p,q,r,s)=false → q= (!(p ^^ r ^^ s)):=by decide +kernel
  have s (z:Nat)(hz:z∈V)(l m:Axis)(lk:l≠k)(lm:l≠m)(km:k≠m)(o:oddShores h m):
      on h (step z k) l= (!(on h z l ^^ on h z k ^^ on h (step z l) k)) :=
    t _ _ _ _ (o _ (List.mem_range.mp hz) _ _ lk lm km)
  have c(z:Nat)(hz:z∈V):=s z hz i j (Ne.symm a) ne b v
  have d(z:Nat)(hz:z∈V):=s z hz j i (Ne.symm b) (Ne.symm ne) a u
  simp only [shape, commute x k j,commute x k i,c x hx,c _ (small x j hx),
    d x hx,d _ (small x i hx),commute x j i]
  have w:∀p q r s a b c d:Bool,
    even (!(p ^^ a ^^ b),!(q ^^ c ^^ d),!(r ^^ a ^^ c),!(s ^^ b ^^ d))=
    even (p,q,r,s):=by decide +kernel
  exact w _ _ _ _ _ _ _ _

theorem descent : ∀x:Fin 256, x.val=0 ∨ ∃i:Axis,step x.val i<x.val:=by
  have p:∀x:Fin 256,x.val=0 ∨ axes.any (fun i=>step x.val i<x.val)=true:=by decide +kernel
  intro x
  rcases p x with z|d
  · exact .inl z
  obtain ⟨i,_,h⟩:= List.any_eq_true.mp d
  exact .inr ⟨i,of_decide_eq_true h⟩

theorem constantOn (f:Nat→Bool)(st:∀x∈V,∀i:Axis,f (step x i)=f x)
    (x:Nat)(hx:x∈V):f x=f 0:=by
  induction x using Nat.strongRecOn with
  | ind n ih =>
    rcases descent ⟨n,List.mem_range.mp hx⟩ with e|⟨i,v⟩
    · change n=0 at e;subst n;rfl
    · exact (st _ hx i).symm.trans (ih _ v (small _ i hx))

theorem uniform (h:Graph)(i j:Axis)(ij:i≠j)(u:oddShores h i)(v:oddShores h j):
    allOdd h ∨ (∀x∈V,even (shape (on h) i j x)=true):=by
  have t:=constantOn (fun x=>even (shape (on h) i j x)) (sides h i j ij u v)
  cases w:even (shape (on h) i j 0)
  · left;intro x hx a b ab
    have l:=List.mem_range.mp hx
    have z:= (t x hx).trans w
    by_cases e:a=i
    · subst a
      by_cases f:b=j
      · subst b;exact z
      · exact v x l i b ab ij f
    by_cases f:b=i
    · subst b
      by_cases g:a=j
      · subst a;rw [sym];exact z
      · exact v x l a i ab g ij
    exact u x l a b ab e f
  · exact .inr (fun x hx=>(t x hx).trans w)
#print axioms uniform
end Shared78
