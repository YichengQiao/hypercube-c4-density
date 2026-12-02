import Templates
namespace Cover57
open Row353
set_option maxHeartbeats 5000000
set_option maxRecDepth 100000
def w927 : Graph := Nat.testBit 0xb000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004042000004b40000880800000080
def p927 : List Nat := [7,35,43,47,68,69,71,74,97,110,612,613,615]
private theorem d927 : Geom w927 p927 ∧ links w927=[(66,74),(66,97),(35,43),(35,97),(66,35),(74,43),(68,66),(69,66),(69,68),(613,612),(102,110),(102,97),(66,102),(74,110),(35,102),(43,110),(102,612),(102,613),(71,66),(7,71),(47,43),(71,68),(615,612),(71,69),(615,613),(102,615)] ∧
    supportOf w927=[97,66,74,35,43,68,612,69,613,102,110,7,47,71,615] ∧ p927.all physicalEdges.contains=true := by unfold Geom; decide +kernel
private theorem price927 (g : Graph) :
    total (links w927) (cut g) + 2*total p927 (fun e => !(g e)) ≤
    3*total (supportOf w927) (fun e => !(g e))+10 := by
  have h := Cover57.t373 (g 43) (g 35) (g 47) (g 110) (g 74) (g 102) (g 66) (g 97) (g 612) (g 613) (g 615) (g 68) (g 69) (g 71) (g 7)
  rw [d927.2.1,d927.2.2.1]
  simp only [p927,total,cut,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero,Bool.xor_comm] at *
  omega
theorem cover927 (g : Graph) (hd : 683≤edgeCount g) (hc : SquareFree g) (hs : Syndrome w927 g) :
    (p927.filter fun e => !(g e)).length ≤ 4 ∧ HitsEmpties g (p927.filter fun e => !(g e)) :=
  smallCover _ _ d927.1 price927 g hd hc hs
theorem excludes927 (h4 : NoSmallEmptyCover) (g : Graph) (hd : 683≤edgeCount g) (hc : SquareFree g) :
    ¬Syndrome w927 g := exclusion _ _ d927.2.2.2 d927.1 price927 h4 g hd hc
def priced927 : Priced := ⟨927,w927,p927,d927.2.2.2,cover927⟩

#print axioms cover927
#print axioms excludes927
end Cover57
