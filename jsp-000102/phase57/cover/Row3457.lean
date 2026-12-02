import Templates
namespace Cover57
open Row353
set_option maxHeartbeats 5000000
set_option maxRecDepth 100000
def w3457 : Graph := Nat.testBit 0x70000000700000000e0c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000808080
def p3457 : List Nat := [7,15,23,175,1026,1027,1033,1068,1069,1070,1100,1101,1102]
private theorem d3457 : Geom w3457 p3457 ∧ links w3457=[(1026,1034),(1034,1033),(1027,1035),(1035,1033),(1027,1026),(1035,1034),(1034,1068),(1035,1100),(1034,1069),(1035,1101),(1069,1068),(1101,1100),(1034,1070),(1035,1102),(1070,1068),(1102,1100),(1070,1069),(1102,1101),(7,15),(7,23),(15,1033),(7,1026),(15,1034),(7,1027),(15,1035),(1068,175)] ∧
    supportOf w3457=[1033,1026,1034,1027,1035,1068,1100,1069,1101,1070,1102,7,15,23,175] ∧ p3457.all physicalEdges.contains=true := by unfold Geom; decide +kernel
private theorem price3457 (g : Graph) :
    total (links w3457) (cut g) + 2*total p3457 (fun e => !(g e)) ≤
    3*total (supportOf w3457) (fun e => !(g e))+10 := by
  have h := Cover57.t373 (g 7) (g 15) (g 23) (g 1027) (g 1026) (g 1035) (g 1034) (g 1033) (g 1100) (g 1101) (g 1102) (g 1069) (g 1070) (g 1068) (g 175)
  rw [d3457.2.1,d3457.2.2.1]
  simp only [p3457,total,cut,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero,Bool.xor_comm] at *
  omega
theorem cover3457 (g : Graph) (hd : 683≤edgeCount g) (hc : SquareFree g) (hs : Syndrome w3457 g) :
    (p3457.filter fun e => !(g e)).length ≤ 4 ∧ HitsEmpties g (p3457.filter fun e => !(g e)) :=
  smallCover _ _ d3457.1 price3457 g hd hc hs
theorem excludes3457 (h4 : NoSmallEmptyCover) (g : Graph) (hd : 683≤edgeCount g) (hc : SquareFree g) :
    ¬Syndrome w3457 g := exclusion _ _ d3457.2.2.2 d3457.1 price3457 h4 g hd hc
def priced3457 : Priced := ⟨3457,w3457,p3457,d3457.2.2.2,cover3457⟩

#print axioms cover3457
#print axioms excludes3457
end Cover57
