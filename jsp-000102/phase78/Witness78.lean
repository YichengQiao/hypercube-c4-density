import Data78
namespace Witness78
open W78 Core75 Bound75 Shared78 Pack78 Repair75 Fold75
set_option maxHeartbeats 900000
set_option maxRecDepth 12500
def Odd (h:Graph)(cut:Nat):=∀x:Fin 256,∀a b:Axis,a≠b→a.val≠cut→b.val≠cut→even (shape (on h) a b x.val)=false
instance (h:Graph)(k:Nat):Decidable (Odd h k):=by unfold Odd;infer_instance
def exactH (i:Axis):=
    (∀h,oddShores h i→11≤distance g h) ∧
    ∃h,agrees g h i ∧ oddShores h i ∧ distance g h=11
theorem measured (i:Axis)(h:Graph)(cs:List Face)(len:cs.length=11)
    (dc:distance g h=11)(ok:check g i.val cs=true)(od:Odd h i.val)
    (k:∀x:Fin 256,on h x.val i=on g x.val i):exactH i:=by
  constructor
  · intro t o
    rw [←len]
    apply checked _ _ _ _ ok
    intro x hx a b ne ai bi
    exact o x (List.mem_range.mp hx) a b ne (fun z=>ai (by rw [z])) (fun z=>bi (by rw [z]))
  refine ⟨h,fun x hx=>k ⟨x,List.mem_range.mp hx⟩,?_,dc⟩
  intro x hx a b ne ai bi
  exact od ⟨x,hx⟩ a b ne (fun z=>ai (Fin.ext z)) (fun z=>bi (Fin.ext z))
theorem lower (h:Graph)(o:allOdd h):17≤distance g h:=by
  have c:check g 8 p8=true:=by native_decide
  exact checked _ _ _ _ c (fun x hx a b ne _ _=>o x hx a b ne)
theorem upper:allOdd r8 ∧ distance g r8=17 ∧ edgeCount r8=682:=by
  have o:Odd r8 8:=by native_decide
  refine ⟨?_,by native_decide,by native_decide⟩
  intro x hx a b ne
  exact o ⟨x,List.mem_range.mp hx⟩ a b ne (by have:=a.isLt;omega) (by have:=b.isLt;omega)
theorem freeWitness:Core75.free g ∧ edgeCount g=665:=by
  have h:∀ x:Fin 256,∀ i j:Axis, i≠j →
    ¬(on g x.val i=true ∧ on g x.val j=true ∧
      on g (step x.val i) j=true ∧ on g (step x.val j) i=true):=by native_decide
  exact ⟨fun x v=>h ⟨x,v⟩,by native_decide⟩
theorem cuts:exactH 5 ∧ exactH 6 ∧ exactH 7:=by
  exact ⟨measured 5 r5 p5 rfl (by native_decide) (by native_decide) (by native_decide) (by native_decide),
         measured 6 r6 p6 rfl (by native_decide) (by native_decide) (by native_decide) (by native_decide),
         measured 7 r7 p7 rfl (by native_decide) (by native_decide) (by native_decide) (by native_decide)⟩
#print axioms lower
#print axioms upper
#print axioms freeWitness
#print axioms cuts
end Witness78
