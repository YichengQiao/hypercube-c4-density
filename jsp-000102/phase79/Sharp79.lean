import Zero79
import Witness78
namespace Sharp79
open Core75 Bound75 Shared78 Repair75 Fold75
open Witness78 (Odd)
set_option maxRecDepth 6500
def H:Graph:=fun n=>decide (((List.range (n%8)).filter (fun a=>(n/8).testBit a)).length%2=1)
def G:Graph:=fun n=>H n ^^ (decide (n%8=0) && (n/8).testBit 1)
theorem free:Core75.free G ∧ edgeCount G=512:=by
  have h:∀ x:Fin 256,∀ i j:Axis, i≠j →
    ¬(on G x.val i=true ∧ on G x.val j=true ∧
      on G (step x.val i) j=true ∧ on G (step x.val j) i=true):=by native_decide
  exact ⟨fun x v=>h ⟨x,v⟩,by native_decide⟩
theorem high:allOdd H ∧ distance G H=64:=by
  have h:Odd H 8:=by native_decide
  refine ⟨?_,by native_decide⟩
  intro x hx a b ne
  exact h ⟨x,List.mem_range.mp hx⟩ a b ne (by have:=a.isLt;omega) (by have:=b.isLt;omega)
theorem zero:oddShores G 0 ∧ oddShores G 1 ∧ distance G G=0:=by
  have test (a:Axis)(q:Odd G a.val):oddShores G a:=by
    intro x hx i j ne u v
    exact q ⟨x,hx⟩ i j ne (fun e=>u (Fin.ext e)) (fun e=>v (Fin.ext e))
  exact ⟨test 0 (by native_decide),test 1 (by native_decide),by native_decide⟩
theorem low (t:Graph)(ok:∀x∈V,even (shape (on t) 0 1 x)=false):64≤distance G t:=by
  have test:∀x:Fin 256,even (shape (on G) 0 1 x.val)=true:=by native_decide
  exact Zero79.opposite 0 1 (by decide) _ _ (fun x hx=>test ⟨x,List.mem_range.mp hx⟩) ok
theorem full (t:Graph)(ok:allOdd t):64≤distance G t:=
  low _ (fun x hx=>ok _ hx 0 1 (by decide))
theorem rest (i:Axis)(hi:i≠0)(hj:i≠1):
    (∀t,oddShores t i→64≤distance G t) ∧ agrees G H i ∧ oddShores H i:=by
  have k:∀j:Axis,j≠0→∀x:Fin 256,on H x.val j=on G x.val j:=by native_decide
  refine ⟨?_,fun x hx=>k i hi ⟨x,List.mem_range.mp hx⟩,?_⟩
  · intro t o
    exact low _ (fun x hx=>o _ (List.mem_range.mp hx) 0 1 (by decide) (Ne.symm hi) (Ne.symm hj))
  intro x hx a b ne _ _
  exact high.1 x (List.mem_range.mpr hx) a b ne
#print axioms free
#print axioms high
#print axioms full
#print axioms zero
#print axioms rest
end Sharp79
