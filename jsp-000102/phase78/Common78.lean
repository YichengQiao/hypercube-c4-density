import Shared78
namespace Common78
open Shared78 Core75 Fold75 Degree75 Bound75 Repair75
set_option maxHeartbeats 1000000
set_option maxRecDepth 5000
theorem full :FullLimit:=by
  intro h o
  have sq:free h:=by
    intro x hx a b ab p
    have f:=o x (List.mem_range.mpr hx) a b ab
    simp [even,shape,p.1,p.2.1,p.2.2.1,p.2.2.2] at f
  exact twoOdd h sq 0 (fun x v a b t _ _=>o x (List.mem_range.mpr v) a b t)
theorem size (i j:Axis)(ne:i≠j):(common i j).length=6:=by
  have q:∀a b:Axis,a≠b→(common a b).length=6:=by decide +kernel
  exact q i j ne
theorem split (i j:Axis)(ne:i≠j)(f:Axis→Nat):
    total (common i j) f+f i+f j=total axes f:=by
  have m:=totalCong axes _ _ (fun a _=>show
    (if decide (a≠i ∧ a≠j) then f a else 0)+(if a=i then f a else 0)+(if a=j then f a else 0)=f a by
    by_cases x:a=i <;>by_cases y:a=j <;> simp [x,y,ne,Ne.symm ne])
  unfold common;rw [filtered]
  simp only [add,pick axes Sites75.nodup,if_pos (Sites75.member _)] at m
  exact m
theorem vertex (L:List Axis)(hn:L.length=6)(f:Axis→Bool):
    6*total L (fun a=>(f a).toNat)≤4+total L (fun a=>total L (fun b=>equal (f a) (f b))):=by
  let u:=total L (fun a=>(f a).toNat)
  let n:=total L (fun a=>(!f a).toNat)
  have w:u+n=6:=by
    unfold u n;rw [←add]
    have a(x:Axis):(f x).toNat+(!f x).toNat=1:=by cases f x <;>rfl
    simp [a,const,hn]
  have t (a:Axis):total L (fun b=>equal (f a) (f b))=u*(f a).toNat+n*(!f a).toNat:=by
    cases e:f a
    · simp [n,equal]
    · simp [u,equal]
  simp only [t,add,scale]
  change 6*u≤4+(u*u+n*n)
  have b:∀x:Fin 7,6*x.val≤4+(x.val*x.val+(6-x.val)*(6-x.val)):=by decide +kernel
  rw [show n=6-u by omega]
  exact b ⟨u,by omega⟩
theorem oddPair (g:Graph)(a b:Axis)(o:∀x∈V,even (shape (on g) a b x)=false):
    eqs (on g) a b=128:=by
  have w:∀u v s t:Bool,even (u,v,s,t)=false→corners equal (u,v,s,t)=2:=by decide +kernel
  have d:=around (on g) (same g) a b equal
  have m:census (on g) a b (corners equal)=512:=by
    unfold census
    have p(x:Nat)(v:x∈V):corners equal (shape (on g) a b x)=2:=w _ _ _ _ (o x v)
    rw [totalCong _ _ _ p,const,vLen]
  change _=4*eqs (on g) a b at d
  omega
theorem commonCost (g:Graph)(i j:Axis)(ne:i≠j)(odd:oddShores g i):
    total (common i j) (dir (on g))≤1066:=by
  let L:=common i j
  have z:L.length=6:=size i j ne
  have mem(a:Axis)(q:a∈L):a≠i:=by
    have b:decide (a≠i∧a≠j)=true:=(List.mem_filter.mp q).2
    exact (of_decide_eq_true b).1
  have b(a:Axis)(u:a∈L):total L (eqs (on g) a)=896:=by
    have c(d:Axis)(v:d∈L):eqs (on g) a d=128+(if d=a then 128 else 0):=by
      by_cases t:d=a
      · subst d;simp [eqs,equal,const,vLen]
      rw [if_neg t,Nat.add_zero]
      exact oddPair g a d (fun x hx=>odd x (List.mem_range.mp hx) a d (Ne.symm t) (mem a u) (mem d v))
    have nd:L.Nodup:=List.filter_sublist.nodup Sites75.nodup
    rw [totalCong _ _ _ c, add,const,z,pick L nd a (fun _=>128),if_pos u]
  let f:=fun (x:Nat)(a b:Axis)=>equal (on g x a) (on g x b)
  have r(a:Axis):total V (fun x=>total L (f x a))=total L (eqs (on g) a):=swapTotals _ _ _
  have q:=totalLe V _ _ (fun x _=>vertex L z (on g x))
  simp only [scale,add,const,vLen] at q
  rw [swapTotals V L,swapTotals V L] at q
  change 6*total L (dir (on g))≤256*4+total L (fun a=>total V (fun x=>total L (f x a))) at q
  simp only [r] at q
  rw [totalCong _ _ _ b,const,z] at q
  change total L (dir (on g))≤1066
  omega
#print axioms full
#print axioms commonCost
end Common78
