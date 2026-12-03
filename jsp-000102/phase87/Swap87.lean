import Facet86
namespace Swap87
open Core75 Groups86 Facet86
set_option maxRecDepth 24000
set_option maxHeartbeats 6000000
def point (x:Nat):=if x.testBit 1 == x.testBit 2 then x else x ^^^ 6
def axis (i:Nat):=if i=1 then 2 else if i=2 then 1 else i
def dir (i:Axis):Axis:=⟨axis i.val,by unfold axis;split <;> (try split) <;> omega⟩
def act (e:Nat):=8*point (e/8)+axis (e%8)
def swap (g:Graph):Graph:=fun e=>g (act e)
theorem geometry:∀x:Fin 256,∀i:Axis,
  point x.val<256 ∧ step x.val i<256 ∧
  point (step x.val i)=step (point x.val) (dir i) ∧
  act (addr x.val i)=addr (point x.val) (dir i) := by decide +kernel
theorem pointTwo:∀x:Fin 256,point (point x.val)=x.val:=by decide +kernel
theorem dirTwo:∀i:Axis, dir (dir i)=i:=by decide +kernel
theorem edge (g:Graph)(x:Nat)(h:x<256)(i:Axis):
    on (swap g) x i=on g (point x) (dir i):=by
  exact congrArg g (geometry ⟨x,h⟩ i).2.2.2
theorem involution (g:Graph)(x:Nat)(h:x<256)(i:Axis):
    on (swap (swap g)) x i=on g x i:=by
  rw [edge _ _ h,edge _ _ (geometry ⟨x,h⟩ i).1,pointTwo ⟨x,h⟩,dirTwo]
theorem freeSwap (g:Graph)(f:free g):free (swap g):=by
  intro x hx i j h q
  have a:=geometry ⟨x,hx⟩ i
  have b:=geometry ⟨x,hx⟩ j
  rw [edge _ _ hx,edge _ _ hx,edge _ _ a.2.1,edge _ _ b.2.1,a.2.2.1,b.2.2.1]at q
  apply f _ a.1 _ _ _ q
  intro e
  exact h ((dirTwo i).symm.trans ((congrArg dir e).trans (dirTwo j)))
def col (i:Fin 7):Fin 7:=⟨axis i.val,by unfold axis;split <;> (try split) <;> omega⟩
def slot (d:Fin 7)(y:Fin 64):Fin 64:=
   ⟨slice (point (lower d y)) (col d).val %64,by omega⟩
theorem column:∀d:Fin 7,∀y:Fin 64, lower d y<128 ∧
  point (128+lower d y)=128+lower (col d) (slot d y) ∧
  point (lower d y)=lower (col d) (slot d y) ∧
  dir (emb d)=emb (col d):=by decide +kernel
theorem far (g:Graph)(m:Nat)(h:codes g m)(d:Fin 7)(y:Fin 64):
  on (swap g) (128+lower d y) (emb d)=m.testBit (64*(col d).val+(slot d y).val):=by
  obtain ⟨a,b,_,c⟩:=column d y
  rw [edge _ _ (by omega),b,c,h]
theorem sumPerm {x y:List Nat}(h:x.Perm y):x.sum=y.sum:=by
  induction h with
  | nil=>rfl
  | cons _ _ ih=>simp only [List.sum_cons,ih]
  | swap _ _ _=>simp only [List.sum_cons];omega
  | trans _ _ ih it=>exact ih.trans it
theorem reindex (xs:List α)(p:α→α)(h:(xs.map p).Perm xs)(f:α→Nat):
   total xs (fun i=>f (p i))=total xs f:=by
  simpa only [List.map_map,Function.comp_def,total] using sumPerm (h.map f)
theorem columns:∀d:Fin 7,((List.finRange 64).map (slot d)).Perm (List.finRange 64):=by decide +kernel
theorem sites:((List.range 128).map point).Perm (List.range 128):=by decide +kernel
theorem count (g:Graph)(d:Fin 7):size (swap g) d=size g (col d):=by
  unfold size
  rw [←reindex _ _ (columns d) (fun y=>(on g (lower (col d) y) (emb (col d))).toNat)]
  apply totalCong
  intro y _
  obtain ⟨a,_,b,c⟩:=column d y
  rw [edge _ _ (by omega),b,c]
theorem joinCount (g:Graph):joins (swap g)=joins g:=by
  unfold joins
  rw [←reindex _ _ sites (fun y=>(on g y (7:Axis)).toNat)]
  apply totalCong
  intro y h
  have a:=List.mem_range.mp h
  rw [edge _ _ (by omega)]
  rfl
#print axioms involution
#print axioms freeSwap
#print axioms count
#print axioms far
#print axioms joinCount
end Swap87
