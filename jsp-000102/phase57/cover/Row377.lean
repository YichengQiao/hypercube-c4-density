import Templates
namespace Cover57
open Row353
set_option maxHeartbeats 5000000
set_option maxRecDepth 100000
def w377 : Graph := Nat.testBit 0x100062000000620000001c0c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000808080
def p377 : List Nat := [7,15,23,1026,1027,1036,1065,1069,1070,1097,1101,1102,1116]
private theorem d377 : Geom w377 p377 ∧ links w377=[(1026,1034),(1034,1065),(1027,1035),(1035,1097),(1027,1026),(1035,1034),(1097,1116),(1036,1034),(1036,1035),(1069,1065),(1101,1097),(1034,1069),(1035,1101),(1070,1065),(1102,1097),(1034,1070),(1035,1102),(1070,1069),(1102,1101),(7,15),(7,23),(7,1026),(15,1034),(7,1027),(15,1035),(15,1036)] ∧
    supportOf w377=[1065,1097,1026,1034,1027,1035,1036,1116,1069,1101,1070,1102,7,15,23] ∧ p377.all physicalEdges.contains=true := by unfold Geom; decide +kernel
private theorem price377 (g : Graph) :
    total (links w377) (cut g) + 2*total p377 (fun e => !(g e)) ≤
    3*total (supportOf w377) (fun e => !(g e))+10 := by
  have h := Cover57.t373 (g 7) (g 15) (g 23) (g 1026) (g 1027) (g 1034) (g 1035) (g 1036) (g 1065) (g 1069) (g 1070) (g 1101) (g 1102) (g 1097) (g 1116)
  rw [d377.2.1,d377.2.2.1]
  simp only [p377,total,cut,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero,Bool.xor_comm] at *
  omega
theorem cover377 (g : Graph) (hd : 683≤edgeCount g) (hc : SquareFree g) (hs : Syndrome w377 g) :
    (p377.filter fun e => !(g e)).length ≤ 4 ∧ HitsEmpties g (p377.filter fun e => !(g e)) :=
  smallCover _ _ d377.1 price377 g hd hc hs
theorem excludes377 (h4 : NoSmallEmptyCover) (g : Graph) (hd : 683≤edgeCount g) (hc : SquareFree g) :
    ¬Syndrome w377 g := exclusion _ _ d377.2.2.2 d377.1 price377 h4 g hd hc
def priced377 : Priced := ⟨377,w377,p377,d377.2.2.2,cover377⟩

#print axioms cover377
#print axioms excludes377
end Cover57
