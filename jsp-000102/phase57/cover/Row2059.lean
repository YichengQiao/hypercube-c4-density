import Templates
namespace Cover57
open Row353
set_option maxHeartbeats 5000000
set_option maxRecDepth 100000
def w2059 : Graph := Nat.testBit 0x9800000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000006060029a00040080
def p2059 : List Nat := [7,18,35,36,39,41,53,61,62,282,563,564,567]
private theorem d2059 : Geom w2059 p2059 ∧ links w2059=[(33,41),(33,18),(35,33),(36,33),(36,35),(564,563),(53,61),(33,53),(41,61),(18,53),(282,61),(54,62),(33,54),(41,62),(18,54),(54,563),(54,564),(54,53),(62,61),(39,33),(7,39),(39,35),(567,563),(39,36),(567,564),(54,567)] ∧
    supportOf w2059=[33,41,18,282,35,563,36,564,53,61,54,62,7,39,567] ∧ p2059.all physicalEdges.contains=true := by unfold Geom; decide +kernel
private theorem price2059 (g : Graph) :
    total (links w2059) (cut g) + 2*total p2059 (fun e => !(g e)) ≤
    3*total (supportOf w2059) (fun e => !(g e))+10 := by
  have h := Cover57.t373 (g 61) (g 53) (g 282) (g 62) (g 41) (g 54) (g 33) (g 18) (g 563) (g 564) (g 567) (g 35) (g 36) (g 39) (g 7)
  rw [d2059.2.1,d2059.2.2.1]
  simp only [p2059,total,cut,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero,Bool.xor_comm] at *
  omega
theorem cover2059 (g : Graph) (hd : 683≤edgeCount g) (hc : SquareFree g) (hs : Syndrome w2059 g) :
    (p2059.filter fun e => !(g e)).length ≤ 4 ∧ HitsEmpties g (p2059.filter fun e => !(g e)) :=
  smallCover _ _ d2059.1 price2059 g hd hc hs
theorem excludes2059 (h4 : NoSmallEmptyCover) (g : Graph) (hd : 683≤edgeCount g) (hc : SquareFree g) :
    ¬Syndrome w2059 g := exclusion _ _ d2059.2.2.2 d2059.1 price2059 h4 g hd hc
def priced2059 : Priced := ⟨2059,w2059,p2059,d2059.2.2.2,cover2059⟩

#print axioms cover2059
#print axioms excludes2059
end Cover57
