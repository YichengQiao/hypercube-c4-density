import Templates
namespace Cover57
open Row353
set_option maxHeartbeats 5000000
set_option maxRecDepth 100000
def w2061 : Graph := Nat.testBit 0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000060006086960000000800080080
def p2061 : List Nat := [7,19,35,68,71,73,74,79,85,86,101,102,1100]
private theorem d2061 : Geom w2061 p2061 ∧ links w2061=[(65,73),(66,74),(66,65),(74,73),(65,19),(66,35),(68,65),(68,66),(65,85),(66,101),(19,85),(35,101),(65,86),(66,102),(19,86),(35,102),(86,85),(102,101),(71,79),(71,65),(79,73),(71,66),(79,74),(7,71),(71,68),(79,1100)] ∧
    supportOf w2061=[65,73,66,74,19,35,68,1100,85,101,86,102,7,71,79] ∧ p2061.all physicalEdges.contains=true := by unfold Geom; decide +kernel
private theorem price2061 (g : Graph) :
    total (links w2061) (cut g) + 2*total p2061 (fun e => !(g e)) ≤
    3*total (supportOf w2061) (fun e => !(g e))+10 := by
  have h := Cover57.t372 (g 7) (g 19) (g 35) (g 68) (g 65) (g 66) (g 71) (g 73) (g 74) (g 79) (g 85) (g 86) (g 101) (g 102) (g 1100)
  rw [d2061.2.1,d2061.2.2.1]
  simp only [p2061,total,cut,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero,Bool.xor_comm] at *
  omega
theorem cover2061 (g : Graph) (hd : 683≤edgeCount g) (hc : SquareFree g) (hs : Syndrome w2061 g) :
    (p2061.filter fun e => !(g e)).length ≤ 4 ∧ HitsEmpties g (p2061.filter fun e => !(g e)) :=
  smallCover _ _ d2061.1 price2061 g hd hc hs
theorem excludes2061 (h4 : NoSmallEmptyCover) (g : Graph) (hd : 683≤edgeCount g) (hc : SquareFree g) :
    ¬Syndrome w2061 g := exclusion _ _ d2061.2.2.2 d2061.1 price2061 h4 g hd hc
def priced2061 : Priced := ⟨2061,w2061,p2061,d2061.2.2.2,cover2061⟩

#print axioms cover2061
#print axioms excludes2061
end Cover57
