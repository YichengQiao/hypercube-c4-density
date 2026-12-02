import Templates
namespace Cover57
open Row353
set_option maxHeartbeats 5000000
set_option maxRecDepth 100000
def w3456 : Graph := Nat.testBit 0x200000000000000000070000000700000008c8c0280
def p3456 : List Nat := [7,9,18,19,23,31,60,61,62,92,93,94,169]
private theorem d3456 : Geom w3456 p3456 ∧ links w3456=[(18,26),(9,26),(19,27),(9,27),(19,18),(27,26),(169,60),(26,60),(27,92),(26,61),(27,93),(61,60),(93,92),(26,62),(27,94),(62,60),(94,92),(62,61),(94,93),(23,31),(7,23),(9,31),(23,18),(31,26),(23,19),(31,27)] ∧
    supportOf w3456=[9,169,18,26,19,27,60,92,61,93,62,94,7,23,31] ∧ p3456.all physicalEdges.contains=true := by unfold Geom; decide +kernel
private theorem price3456 (g : Graph) :
    total (links w3456) (cut g) + 2*total p3456 (fun e => !(g e)) ≤
    3*total (supportOf w3456) (fun e => !(g e))+10 := by
  have h := Cover57.t373 (g 23) (g 31) (g 7) (g 19) (g 18) (g 27) (g 26) (g 9) (g 92) (g 93) (g 94) (g 61) (g 62) (g 60) (g 169)
  rw [d3456.2.1,d3456.2.2.1]
  simp only [p3456,total,cut,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero,Bool.xor_comm] at *
  omega
theorem cover3456 (g : Graph) (hd : 683≤edgeCount g) (hc : SquareFree g) (hs : Syndrome w3456 g) :
    (p3456.filter fun e => !(g e)).length ≤ 4 ∧ HitsEmpties g (p3456.filter fun e => !(g e)) :=
  smallCover _ _ d3456.1 price3456 g hd hc hs
theorem excludes3456 (h4 : NoSmallEmptyCover) (g : Graph) (hd : 683≤edgeCount g) (hc : SquareFree g) :
    ¬Syndrome w3456 g := exclusion _ _ d3456.2.2.2 d3456.1 price3456 h4 g hd hc
def priced3456 : Priced := ⟨3456,w3456,p3456,d3456.2.2.2,cover3456⟩

#print axioms cover3456
#print axioms excludes3456
end Cover57
