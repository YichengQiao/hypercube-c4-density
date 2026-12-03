import Core75
import Rect85
namespace Layers85
open Core75
def internal (g:Graph)(i:Axis):Prop:=∀x<256,∀a b:Axis,a≠i→b≠i→a≠b→
    ¬(on g x a=true ∧ on g x b=true ∧ on g (step x a) b=true ∧ on g (step x b) a=true)
def common (g:Graph)(i:Axis)(x:Nat)(j:Axis):Prop:=
    on g x j=true ∧ on g (step x i) j=true
def joined (g:Graph)(i:Axis)(x:Nat)(j:Axis):Prop:=
    on g x i=true ∧ on g (step x j) i=true
def independent (g:Graph)(i:Axis):Prop:=∀x<256,∀j:Axis,j≠i→common g i x j→¬joined g i x j

theorem split (g:Graph)(i:Axis):free g ↔ internal g i ∧ independent g i:=by
  constructor
  · intro h
    exact ⟨fun x hx a b _ _ n=>h x hx a b n,fun x hx j n p q=>
      h x hx i j (Ne.symm n) ⟨q.1,p.1,p.2,q.2⟩⟩
  rintro ⟨s,t⟩ x hx a b n u
  by_cases e:a=i
  · subst a
    exact t x hx b (Ne.symm n) ⟨u.2.1,u.2.2.1⟩ ⟨u.1,u.2.2.2⟩
  by_cases f:b=i
  · subst b
    exact t x hx a n ⟨u.1,u.2.2.2⟩ ⟨u.2.1,u.2.2.1⟩
  exact s x hx a b e f n u

theorem transfer (g h:Graph)(i:Axis)(ok:free g)(s:internal h i)(no:¬free h)
    (sameJoins:∀x<256,∀j:Axis,j≠i→joined h i x j→joined g i x j):
    ∃x,x<256 ∧ ∃j:Axis,j≠i ∧ common h i x j ∧ ¬common g i x j ∧ joined g i x j:=by
  apply Classical.byContradiction;intro reject
  apply no
  apply (split _ i).mpr
  refine ⟨s,?_⟩
  intro x hx j n p q
  have z:=sameJoins x hx j n q
  have t:=((split _ i).mp ok).2 x hx j n
  exact reject ⟨x,hx,j,n,p,fun w=>t w z,z⟩
open Rect85
def sites (i:Axis):=V.filter (fun x=> !x.testBit i.val)
set_option maxRecDepth 12000
set_option maxHeartbeats 6000000
theorem siteCount : ∀i:Axis,(sites i).length=128:=by decide +kernel
theorem ends (ps:List (Nat × Nat)):(endpoints ps).length=2*ps.length:=by
  induction ps with
  | nil=>rfl
  | cons _ _ ih=>simp only [endpoints,List.length_cons,ih];omega
def actual (g:Graph)(i:Axis)(ps:List (Nat × Nat)):=∀p∈ps,
  p.1<256 ∧ ∃j:Axis,j≠i ∧ p.2=step p.1 j ∧ common g i p.1 j
theorem fortyThree (g:Graph)(i:Axis)(ok:free g)
    (number:85≤count (fun x=>on g x i) (sites i))
    (ps:List (Nat × Nat))(rest:List Nat)
    (partition:(endpoints ps++rest).Perm (sites i))(pairs:actual g i ps):
    ps.length≤43 ∧ (ps.length=43→∀x∈rest,on g x i=true):=by
  have sz:=partition.length_eq
  rw [List.length_append,ends,siteCount]at sz
  have a:∀p∈ps,¬(on g p.1 i=true ∧ on g p.2 i=true):=by
    intro p hp
    obtain ⟨b,j,n,v,m⟩:=pairs p hp
    rw [v]
    exact ((split g i).mp ok).2 p.1 b j n m
  obtain ⟨x,y⟩:=exposed (fun r=>on g r i) _ _ _ partition a
  exact ⟨by omega,fun h=>y (by omega)⟩
#print axioms fortyThree
#print axioms split
#print axioms transfer
end Layers85
