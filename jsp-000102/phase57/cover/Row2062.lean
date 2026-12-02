import Templates
namespace Cover57
open Row353
set_option maxHeartbeats 5000000
set_option maxRecDepth 100000
def w2062 : Graph := Nat.testBit 0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000700000007000000c8c8202
def p2062 : List Nat := [1,9,15,23,26,27,52,53,54,84,85,86,599]
private theorem d2062 : Geom w2062 p2062 ∧ links w2062=[(1,9),(18,26),(1,18),(9,26),(19,27),(1,19),(9,27),(19,18),(27,26),(18,52),(19,84),(18,53),(19,85),(53,52),(85,84),(18,54),(19,86),(54,52),(86,84),(54,53),(86,85),(1,23),(15,9),(23,18),(23,19),(86,599)] ∧
    supportOf w2062=[1,9,18,26,19,27,52,84,53,85,54,86,15,23,599] ∧ p2062.all physicalEdges.contains=true := by unfold Geom; decide +kernel
private theorem price2062 (g : Graph) :
    total (links w2062) (cut g) + 2*total p2062 (fun e => !(g e)) ≤
    3*total (supportOf w2062) (fun e => !(g e))+10 := by
  have h := Cover57.t373 (g 9) (g 1) (g 15) (g 26) (g 27) (g 18) (g 19) (g 23) (g 52) (g 53) (g 54) (g 84) (g 85) (g 86) (g 599)
  rw [d2062.2.1,d2062.2.2.1]
  simp only [p2062,total,cut,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero,Bool.xor_comm] at *
  omega
theorem cover2062 (g : Graph) (hd : 683≤edgeCount g) (hc : SquareFree g) (hs : Syndrome w2062 g) :
    (p2062.filter fun e => !(g e)).length ≤ 4 ∧ HitsEmpties g (p2062.filter fun e => !(g e)) :=
  smallCover _ _ d2062.1 price2062 g hd hc hs
theorem excludes2062 (h4 : NoSmallEmptyCover) (g : Graph) (hd : 683≤edgeCount g) (hc : SquareFree g) :
    ¬Syndrome w2062 g := exclusion _ _ d2062.2.2.2 d2062.1 price2062 h4 g hd hc
def priced2062 : Priced := ⟨2062,w2062,p2062,d2062.2.2.2,cover2062⟩

#print axioms cover2062
#print axioms excludes2062
end Cover57
