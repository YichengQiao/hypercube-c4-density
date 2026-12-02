import Templates
namespace Cover57
open Row353
set_option maxHeartbeats 5000000
set_option maxRecDepth 100000
def w2060 : Graph := Nat.testBit 0x8000000000000000000000000060006016960000000800080080
def p2060 : List Nat := [7,19,35,68,71,73,74,76,85,86,101,102,207]
private theorem d2060 : Geom w2060 p2060 ∧ links w2060=[(65,73),(66,74),(66,65),(74,73),(65,19),(66,35),(68,76),(68,65),(76,73),(68,66),(76,74),(65,85),(66,101),(19,85),(35,101),(65,86),(66,102),(19,86),(35,102),(86,85),(102,101),(71,65),(71,66),(7,71),(71,68),(76,207)] ∧
    supportOf w2060=[65,73,66,74,19,35,68,76,85,101,86,102,7,71,207] ∧ p2060.all physicalEdges.contains=true := by unfold Geom; decide +kernel
private theorem price2060 (g : Graph) :
    total (links w2060) (cut g) + 2*total p2060 (fun e => !(g e)) ≤
    3*total (supportOf w2060) (fun e => !(g e))+10 := by
  have h := Cover57.t353 (g 76) (g 68) (g 207) (g 73) (g 74) (g 71) (g 65) (g 66) (g 7) (g 19) (g 85) (g 86) (g 35) (g 101) (g 102)
  rw [d2060.2.1,d2060.2.2.1]
  simp only [p2060,total,cut,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero,Bool.xor_comm] at *
  omega
theorem cover2060 (g : Graph) (hd : 683≤edgeCount g) (hc : SquareFree g) (hs : Syndrome w2060 g) :
    (p2060.filter fun e => !(g e)).length ≤ 4 ∧ HitsEmpties g (p2060.filter fun e => !(g e)) :=
  smallCover _ _ d2060.1 price2060 g hd hc hs
theorem excludes2060 (h4 : NoSmallEmptyCover) (g : Graph) (hd : 683≤edgeCount g) (hc : SquareFree g) :
    ¬Syndrome w2060 g := exclusion _ _ d2060.2.2.2 d2060.1 price2060 h4 g hd hc
def priced2060 : Priced := ⟨2060,w2060,p2060,d2060.2.2.2,cover2060⟩

#print axioms cover2060
#print axioms excludes2060
end Cover57
