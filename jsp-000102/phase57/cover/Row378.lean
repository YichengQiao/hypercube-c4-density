import Templates
namespace Cover57
open Row353
set_option maxHeartbeats 5000000
set_option maxRecDepth 100000
def w378 : Graph := Nat.testBit 0x640000000000000064000000000000001a180000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008000000000000000008000008080
def p378 : List Nat := [7,15,39,111,1027,1028,1033,1098,1101,1102,1162,1165,1166]
private theorem d378 : Geom w378 p378 ∧ links w378=[(1027,1035),(1035,1033),(1035,1098),(1028,1036),(1036,1033),(1036,1162),(1028,1027),(1036,1035),(1101,1098),(1165,1162),(1035,1101),(1036,1165),(1102,1098),(1166,1162),(1035,1102),(1036,1166),(1102,1101),(1166,1165),(7,15),(15,1033),(7,39),(1098,111),(7,1027),(15,1035),(7,1028),(15,1036)] ∧
    supportOf w378=[1033,1098,1162,1027,1035,1028,1036,1101,1165,1102,1166,7,15,39,111] ∧ p378.all physicalEdges.contains=true := by unfold Geom; decide +kernel
private theorem price378 (g : Graph) :
    total (links w378) (cut g) + 2*total p378 (fun e => !(g e)) ≤
    3*total (supportOf w378) (fun e => !(g e))+10 := by
  have h := Cover57.t373 (g 7) (g 15) (g 39) (g 1028) (g 1027) (g 1036) (g 1035) (g 1033) (g 1162) (g 1165) (g 1166) (g 1101) (g 1102) (g 1098) (g 111)
  rw [d378.2.1,d378.2.2.1]
  simp only [p378,total,cut,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero,Bool.xor_comm] at *
  omega
theorem cover378 (g : Graph) (hd : 683≤edgeCount g) (hc : SquareFree g) (hs : Syndrome w378 g) :
    (p378.filter fun e => !(g e)).length ≤ 4 ∧ HitsEmpties g (p378.filter fun e => !(g e)) :=
  smallCover _ _ d378.1 price378 g hd hc hs
theorem excludes378 (h4 : NoSmallEmptyCover) (g : Graph) (hd : 683≤edgeCount g) (hc : SquareFree g) :
    ¬Syndrome w378 g := exclusion _ _ d378.2.2.2 d378.1 price378 h4 g hd hc
def priced378 : Priced := ⟨378,w378,p378,d378.2.2.2,cover378⟩

#print axioms cover378
#print axioms excludes378
end Cover57
