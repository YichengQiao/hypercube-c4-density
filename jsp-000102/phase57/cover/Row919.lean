import Templates
namespace Cover57
open Row353
set_option maxHeartbeats 5000000
set_option maxRecDepth 100000
def w919 : Graph := Nat.testBit 0x98000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000060600002049c0080
def p919 : List Nat := [7,19,20,23,26,33,53,61,62,319,563,564,567]
private theorem d919 : Geom w919 p919 ∧ links w919=[(18,26),(33,18),(19,18),(20,18),(20,19),(564,563),(53,61),(33,53),(18,53),(26,61),(54,62),(33,54),(18,54),(26,62),(54,563),(54,564),(54,53),(62,61),(7,23),(23,18),(23,19),(567,563),(23,20),(567,564),(61,319),(54,567)] ∧
    supportOf w919=[33,18,26,19,563,20,564,53,61,54,62,7,23,319,567] ∧ p919.all physicalEdges.contains=true := by unfold Geom; decide +kernel
private theorem price919 (g : Graph) :
    total (links w919) (cut g) + 2*total p919 (fun e => !(g e)) ≤
    3*total (supportOf w919) (fun e => !(g e))+10 := by
  have h := Cover57.t373 (g 61) (g 53) (g 319) (g 62) (g 26) (g 54) (g 18) (g 33) (g 563) (g 564) (g 567) (g 19) (g 20) (g 23) (g 7)
  rw [d919.2.1,d919.2.2.1]
  simp only [p919,total,cut,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero,Bool.xor_comm] at *
  omega
theorem cover919 (g : Graph) (hd : 683≤edgeCount g) (hc : SquareFree g) (hs : Syndrome w919 g) :
    (p919.filter fun e => !(g e)).length ≤ 4 ∧ HitsEmpties g (p919.filter fun e => !(g e)) :=
  smallCover _ _ d919.1 price919 g hd hc hs
theorem excludes919 (h4 : NoSmallEmptyCover) (g : Graph) (hd : 683≤edgeCount g) (hc : SquareFree g) :
    ¬Syndrome w919 g := exclusion _ _ d919.2.2.2 d919.1 price919 h4 g hd hc
def priced919 : Priced := ⟨919,w919,p919,d919.2.2.2,cover919⟩

#print axioms cover919
#print axioms excludes919
end Cover57
