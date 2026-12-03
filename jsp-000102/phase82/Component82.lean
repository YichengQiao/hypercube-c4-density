import Group82
namespace Component82
open Core75 Fold75 Degree75 Shared78 Project80 Columns79 Projected81 Budget81 Panel82 Load82 Group82
set_option maxHeartbeats 1200000
set_option maxRecDepth 5700

def exterior (g H:Graph)(i a:Axis)(x:Nat):=
  ((!slope (mark g H i) x a) && (diff g H x a ^^ diff g H (step x i) a)).toNat

theorem whereDefects (g H:Graph)(i:Axis)(ho:allOdd H):
    load g H i (mark g H i) false+load g H i (mark g H i) true+slots i (exterior g H i)=
    4*Parity81.value g i:=by
  rw [←(Parity81.column g i).1]
  unfold load crossing slots
  rw [←add,←add]
  apply totalCong;intro a ha
  rw [←add,←add]
  apply totalCong;intro x hx
  have t:=Budget81.localEq g H i a ha x hx ho
  have k:∀p q b:Bool,
      (b && (p==false) && (q==false)).toNat + (b && (p==true) && (q==true)).toNat+
        ((!b)&&(p^^q)).toNat+p.toNat+q.toNat=b.toNat+2*(overlap b p q).toNat:=by decide +kernel
  have w:=k (diff g H x a) (diff g H (step x i) a) (slope (mark g H i) x a)
  unfold exterior paySlot Charge79.D waste at *
  omega

theorem components (g H:Graph)(i:Axis)(p:Star81.preferred g H i)(k:Nat)
    (partition:Parts g H i (mark g H i) k):
    4*(colCost g H i+2*k)+2*load g H i (mark g H i) true+slots i (exterior g H i)
       ≤4*Parity81.value g i:=by
  have h:=many g H i _ k p partition
  have d:=whereDefects g H i p.1.1
  have t:volume (mark g H i)=2*colCost g H i:=price g H i
  omega

theorem nonempty (g H:Graph)(i:Axis)(h:0<colCost g H i):Parts g H i (mark g H i) 1:=by
  have t:volume (mark g H i)=2*colCost g H i:=Columns79.price g H i
  exact Parts.one _ ⟨fun x _=>equalBit _ _ _ x,fun _ _ e=>e⟩ (by omega)

theorem lower {α:Type}(l:List α)(f:α→Nat)(x:α)(h:x∈l):f x≤total l f:=by
  induction l with
  | nil=>simp at h
  | cons a l ih=>
    change f x≤f a+total l f
    rcases List.mem_cons.mp h with r|r
    · subst x;omega
    have z:=ih r;omega
theorem slot (i a:Axis)(x:Nat)(h:a≠i)(v:x∈V)(f:Axis→Nat→Nat):f a x≤slots i f:=
  Nat.le_trans (lower V (f a) x v) (lower (plane i) (fun b=>total V (f b)) a ((memCommon i i a).mpr ⟨h,h⟩))

def clean (g H:Graph)(i:Axis):=
  ∀a:Axis,a≠i→∀x∈V,
   if slope (mark g H i) x a then diff g H x a=false ∨ diff g H (step x i) a=false
   else diff g H x a=diff g H (step x i) a

theorem equality (g H:Graph)(i:Axis)(p:Star81.preferred g H i)
    (e:Parity81.value g i=colCost g H i+2)(pos:0<colCost g H i):
    clean g H i ∧ (∀k,Parts g H i (mark g H i) k→k≤1) ∧
    (∀s:Bool,2*Shore81.edits g H i s+colCost g H i=distance g H ∧
       ∀R,Copy81.fixed R i s→Shore81.edits g H i s≤Shore81.edits g R i s):=by
  have w:=components g H i p 1 (nonempty _ _ _ pos)
  refine ⟨?_,fun k v=>by have t:=components _ _ _ p k v;omega,?_⟩
  · intro a h x v
    have u:=slot i a x h v (exterior g H i)
    have t:=slot i a x h v (paySlot g H i (mark g H i) true)
    change _≤load g H i (mark g H i) true at t
    have a1:paySlot g H i (mark g H i) true a x=0:=by omega
    have a2:exterior g H i a x=0:=by omega
    have tab:∀s p q:Bool,(s && (p==true) && (q==true)).toNat=0→
        ((!s) && (p^^q)).toNat=0→(if s then p=false ∨ q=false else p=q):=by decide +kernel
    exact tab _ _ _ a1 a2
  have a(s:Bool):Copy81.fixed H i s:=fun x v _ b c ne _ _=>p.1.1 x v b c ne
  have m:=Shore81.strict g H H i true p pos (a true)
  have n:=Shore81.strict g H H i false p pos (a false)
  have d:=Column81.sameParity g H p.1.1 i
  have j:=Shore81.split g H i
  intro s
  have t:2*Shore81.edits g H i s+colCost g H i=distance g H:=by cases s <;>omega
  exact ⟨t,fun R z=>by have c:=Shore81.strict g R H i s p pos z;omega⟩
#print axioms components
#print axioms equality
end Component82
