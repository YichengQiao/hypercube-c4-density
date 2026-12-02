import Templates
namespace Cover57
open Row353
set_option maxHeartbeats 5000000
set_option maxRecDepth 100000
def w905 : Graph := Nat.testBit 0xe000000000000000e0000000000080181a00008404
def p905 : List Nat := [2,10,15,33,43,44,55,101,102,103,165,166,167]
private theorem d905 : Geom w905 p905 ∧ links w905=[(2,10),(2,33),(35,43),(35,33),(2,35),(10,43),(36,44),(36,33),(2,36),(10,44),(36,35),(44,43),(35,101),(36,165),(35,102),(36,166),(102,101),(166,165),(33,55),(15,10),(35,103),(36,167),(103,101),(167,165),(103,102),(167,166)] ∧
    supportOf w905=[33,2,10,35,43,36,44,101,165,102,166,15,55,103,167] ∧ p905.all physicalEdges.contains=true := by unfold Geom; decide +kernel
private theorem price905 (g : Graph) :
    total (links w905) (cut g) + 2*total p905 (fun e => !(g e)) ≤
    3*total (supportOf w905) (fun e => !(g e))+10 := by
  have h := Cover57.t353 (g 10) (g 2) (g 15) (g 43) (g 44) (g 33) (g 35) (g 36) (g 55) (g 101) (g 102) (g 103) (g 165) (g 166) (g 167)
  rw [d905.2.1,d905.2.2.1]
  simp only [p905,total,cut,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero,Bool.xor_comm] at *
  omega
theorem cover905 (g : Graph) (hd : 683≤edgeCount g) (hc : SquareFree g) (hs : Syndrome w905 g) :
    (p905.filter fun e => !(g e)).length ≤ 4 ∧ HitsEmpties g (p905.filter fun e => !(g e)) :=
  smallCover _ _ d905.1 price905 g hd hc hs
theorem excludes905 (h4 : NoSmallEmptyCover) (g : Graph) (hd : 683≤edgeCount g) (hc : SquareFree g) :
    ¬Syndrome w905 g := exclusion _ _ d905.2.2.2 d905.1 price905 h4 g hd hc
def priced905 : Priced := ⟨905,w905,p905,d905.2.2.2,cover905⟩

#print axioms cover905
#print axioms excludes905
end Cover57
