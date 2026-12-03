import Pack82
import Witness75
namespace Example82
open Core75 Fold75 Shared78 Degree75 Columns79 Defect80
set_option maxRecDepth 10000
set_option maxHeartbeats 0
def H := Witness75.graph
def blocks : List (List Nat) :=
  [[1277,1404,1434,1449,1467],
   [1221,1408,1410,1411,1478],
   [502,884,929,944,947],
   [462,717,896,906,907],
   [93,272,283,284,350],
   [44,169,171,238,239],
   [20,144,147,213,214],
   [1824,1833,1835,1866,1900],
   [1366,1793,1808,1811,1876],
   [1636,1666,1696,1699,1761],
   [1564,1680,1691,1737,1754],
   [1072,1075,1076,1106,1121],
   [1024,1035,1036,1097,1098],
   [560,571,572,602,617],
   [513,515,516,576,578],
   [289,291,292,322,352]]
def tab : Array Nat := ((List.range 16).foldl
  (fun t i=> blocks[i]!.foldl (fun t n=>t.set! n (i+1)) t) (Array.replicate 2048 17))
def base : Array Bool := ((List.range 2048).map H).toArray
def G (k:Fin 17) : Graph := fun n=>(base[n]?.getD false) ^^ decide (tab[n]?.getD 17 ≤ k.val)
def lonely (k:Fin 17):=∀x:Fin 256,∀a:Axis,a≠3 →
  diff (G k) H x 3=true → diff (G k) H (step x a) 3=false

theorem family (k:Fin 17):
  free (G k) ∧ Star81.preferred (G k) H 3 ∧ distance (G k) H=5*k.val ∧
  colCost (G k) H 3=k.val ∧ Parity81.value (G k) 3=3*k.val ∧
  Defect80.scaled (G k)=8*23*k.val ∧ lonely k ∧
  edgeCount (G k)+3*(min k.val 7)+5*(k.val-7)=682:=by
  have h:∀x:Fin 256,∀i j:Axis,i≠j→even (shape (on H) i j x.val)=false:=by native_decide
  have g:∀k:Fin 17,∀x:Fin 256,∀i j:Axis,i≠j→
    ¬(on (G k) x.val i=true ∧ on (G k) x.val j=true ∧ on (G k) (step x.val i) j=true ∧ on (G k) (step x.val j) i=true):=by native_decide
  have f:∀k:Fin 17,distance (G k) H=5*k.val ∧
    colCost (G k) H 3=k.val ∧ Parity81.value (G k) 3=3*k.val ∧
    Defect80.scaled (G k)=8*23*k.val ∧ lonely k ∧
    edgeCount (G k)+3*(min k.val 7)+5*(k.val-7)=682:=by unfold lonely;native_decide
  have q:∀k:Fin 17,Charge79.sum (Pack82.load (G k))=208*k.val ∧
    ∀ a:Axis,∀x:Fin 256,Pack82.load (G k) a x ≤5+(if a=3 then Charge79.D (G k) H a x else 0):=by native_decide
  exact ⟨fun x v=>g k ⟨x,v⟩,Pack82.optimal _ _ k.val
     (fun x v=>h ⟨x,List.mem_range.mp v⟩) (f k).1 (f k).2.1 (q k).1 (q k).2,f k⟩
#print axioms family
end Example82
