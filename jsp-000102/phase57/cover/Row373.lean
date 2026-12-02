import Templates
namespace Cover57
open Row353
set_option maxHeartbeats 5000000
set_option maxRecDepth 100000
def w373 : Graph := Nat.testBit 0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000062000000620000001c0c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000808080
def p373 : List Nat := [7,15,23,1026,1027,1036,1065,1069,1070,1097,1101,1102,1612]
private theorem d373 : Geom w373 p373 ∧ links w373=[(1026,1034),(1034,1065),(1027,1035),(1035,1097),(1027,1026),(1035,1034),(1036,1034),(1036,1035),(1069,1065),(1101,1097),(1034,1069),(1035,1101),(1070,1065),(1102,1097),(1034,1070),(1035,1102),(1102,1612),(1070,1069),(1102,1101),(7,15),(7,23),(7,1026),(15,1034),(7,1027),(15,1035),(15,1036)] ∧
    supportOf w373=[1065,1097,1026,1034,1027,1035,1036,1612,1069,1101,1070,1102,7,15,23] ∧ p373.all physicalEdges.contains=true := by unfold Geom; decide +kernel
private theorem price373 (g : Graph) :
    total (links w373) (cut g) + 2*total p373 (fun e => !(g e)) ≤
    3*total (supportOf w373) (fun e => !(g e))+10 := by
  have h := Cover57.t373 (g 7) (g 15) (g 23) (g 1026) (g 1027) (g 1034) (g 1035) (g 1036) (g 1065) (g 1069) (g 1070) (g 1097) (g 1101) (g 1102) (g 1612)
  rw [d373.2.1,d373.2.2.1]
  simp only [p373,total,cut,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero,Bool.xor_comm] at *
  omega
theorem cover373 (g : Graph) (hd : 683≤edgeCount g) (hc : SquareFree g) (hs : Syndrome w373 g) :
    (p373.filter fun e => !(g e)).length ≤ 4 ∧ HitsEmpties g (p373.filter fun e => !(g e)) :=
  smallCover _ _ d373.1 price373 g hd hc hs
theorem excludes373 (h4 : NoSmallEmptyCover) (g : Graph) (hd : 683≤edgeCount g) (hc : SquareFree g) :
    ¬Syndrome w373 g := exclusion _ _ d373.2.2.2 d373.1 price373 h4 g hd hc
def priced373 : Priced := ⟨373,w373,p373,d373.2.2.2,cover373⟩

#print axioms cover373
#print axioms excludes373
end Cover57
