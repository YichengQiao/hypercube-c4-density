import Templates
namespace Cover57
open Row353
set_option maxHeartbeats 5000000
set_option maxRecDepth 100000
def w2066 : Graph := Nat.testBit 0x9800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004060029a24040080
def p2066 : List Nat := [7,18,26,29,35,36,39,41,53,62,563,564,567]
private theorem d2066 : Geom w2066 p2066 ∧ links w2066=[(33,41),(18,26),(33,18),(41,26),(35,33),(36,33),(36,35),(564,563),(33,53),(18,53),(29,26),(54,62),(33,54),(41,62),(18,54),(26,62),(54,563),(54,564),(54,53),(39,33),(7,39),(39,35),(567,563),(39,36),(567,564),(54,567)] ∧
    supportOf w2066=[33,41,18,26,35,563,36,564,29,53,54,62,7,39,567] ∧ p2066.all physicalEdges.contains=true := by unfold Geom; decide +kernel
private theorem price2066 (g : Graph) :
    total (links w2066) (cut g) + 2*total p2066 (fun e => !(g e)) ≤
    3*total (supportOf w2066) (fun e => !(g e))+10 := by
  have h := Cover57.t373 (g 26) (g 18) (g 29) (g 62) (g 41) (g 54) (g 33) (g 53) (g 563) (g 564) (g 567) (g 35) (g 36) (g 39) (g 7)
  rw [d2066.2.1,d2066.2.2.1]
  simp only [p2066,total,cut,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero,Bool.xor_comm] at *
  omega
theorem cover2066 (g : Graph) (hd : 683≤edgeCount g) (hc : SquareFree g) (hs : Syndrome w2066 g) :
    (p2066.filter fun e => !(g e)).length ≤ 4 ∧ HitsEmpties g (p2066.filter fun e => !(g e)) :=
  smallCover _ _ d2066.1 price2066 g hd hc hs
theorem excludes2066 (h4 : NoSmallEmptyCover) (g : Graph) (hd : 683≤edgeCount g) (hc : SquareFree g) :
    ¬Syndrome w2066 g := exclusion _ _ d2066.2.2.2 d2066.1 price2066 h4 g hd hc
def priced2066 : Priced := ⟨2066,w2066,p2066,d2066.2.2.2,cover2066⟩

#print axioms cover2066
#print axioms excludes2066
end Cover57
