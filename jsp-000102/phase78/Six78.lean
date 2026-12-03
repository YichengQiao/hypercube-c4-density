import Fiber78
namespace Six78
open Core75 Degree75 Fold75 Orbit78 Shared78 Bound75
open Fiber78
set_option maxRecDepth 5400
set_option maxHeartbeats 900000
def w (l:List Axis)(g:Graph)(x:Nat):=total l fun i=>(on g x i).toNat
theorem vertex (L:List Axis)(hn:L.length=6)(f:Axis→Bool):
    6*total L (fun a=>(f a).toNat)+4*charge (total L (fun a=>(f a).toNat)+1)=4+total L (fun a=>total L (fun b=>equal (f a) (f b))):=by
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
  change 6*u+4*charge (u+1)=4+(u*u+n*n)
  have b:∀x:Fin 7,6*x.val+4*charge (x.val+1)=4+(x.val*x.val+(6-x.val)*(6-x.val)):=by decide +kernel
  rw [show n=6-u by omega]
  exact b ⟨u,by omega⟩

theorem incidence (g:Graph)(l:List Axis)(nd:l.Nodup)(n:l.length=6)
    (odd:∀x∈V,∀a∈l,∀c∈l,a≠c→even (shape (on g) a c x)=false)
    (x:Nat)(hx:x∈V)(b:Bool):
    3*sum l x b (w l g)+2*sum l x b (fun y=>charge (w l g y+1))=400:=by
  let eq:=fun y a c=>equal (on g y a) (on g y c)
  have e(a:Axis)(ha:a∈l)(c:Axis)(hc:c∈l):
      sum l x b (fun y=>eq y a c)=16+if c=a then 16 else 0:=by
    by_cases h:c=a
    · subst c;simp [eq,equal,constant _ _ _ n]
    rw [if_neg h,Nat.add_zero]
    exact Fiber78.pair l n g a c ha hc (fun y h'=>odd y h' a ha c hc (Ne.symm h)) x hx b
  have v(a:Axis)(ha:a∈l):sum l x b (fun y=>total l (eq y a))=112:=by
    rw [switch l x b n,totalCong _ _ _ (e a ha),add,const,n,pick _ nd a (fun _=>16),if_pos ha]
  have m:sum l x b (fun y=>total l (fun a=>total l (eq y a)))=672:=by
    rw [switch l x b n,totalCong _ _ _ v,const,n]
  have t:=congrW l x b hx _ _ (fun y _=>vertex l n (on g y))
  change sum l x b (fun y=>6*w l g y+4*charge (w l g y+1))=
     sum l x b (fun y=>4+total l (fun a=>total l (eq y a))) at t
  simp only [addW,factor,constant _ _ _ n,m] at t
  omega
theorem cap (g:Graph)(i j:Axis)(ne:i≠j)(o:oddShores g i):
    total (common i j) (dir (on g))≤1056:=by
  let L:=common i j
  have nd:L.Nodup:=List.filter_sublist.nodup Sites75.nodup
  have n:L.length=6:=Common78.size i j ne
  have mem(a:Axis)(q:a∈L):a≠i:=by
    have b:decide (a≠i∧a≠j)=true:=(List.mem_filter.mp q).2
    exact (of_decide_eq_true b).1
  have lim(x:Nat)(hx:x∈V):walk L (w L g) x≤264:=by
    have b:=incidence g L nd n (fun u v a h c k d=>o u (List.mem_range.mp v) a c d (mem a h) (mem c k)) x hx
    have t:=b true;have z:=b false
    have u:=whole L x (w L g)
    omega
  have y:=totalLe _ _ _ lim
  rw [times,n,const,vLen]at y
  unfold w at y
  rw [swapTotals V L]at y
  change 64*total (common i j) (dir (on g))≤_ at y
  omega
#print axioms incidence
#print axioms cap
end Six78
