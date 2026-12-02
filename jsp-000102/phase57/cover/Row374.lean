import Templates
namespace Cover57
open Row353
set_option maxHeartbeats 5000000
set_option maxRecDepth 100000
def w374 : Graph := Nat.testBit 0x640000000000000064000000000000001a180000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000000008000008080
def p374 : List Nat := [7,15,39,335,1027,1028,1033,1098,1101,1102,1162,1165,1166]
private theorem d374 : Geom w374 p374 ∧ links w374=[(1027,1035),(1035,1033),(1035,1098),(1028,1036),(1036,1033),(1036,1162),(1028,1027),(1036,1035),(1101,1098),(1165,1162),(1035,1101),(1036,1165),(1102,1098),(1166,1162),(1035,1102),(1036,1166),(1102,1101),(1166,1165),(7,15),(15,1033),(7,39),(7,1027),(15,1035),(7,1028),(15,1036),(1101,335)] ∧
    supportOf w374=[1033,1098,1162,1027,1035,1028,1036,1101,1165,1102,1166,7,15,39,335] ∧ p374.all physicalEdges.contains=true := by unfold Geom; decide +kernel
private theorem price374 (g : Graph) :
    total (links w374) (cut g) + 2*total p374 (fun e => !(g e)) ≤
    3*total (supportOf w374) (fun e => !(g e))+10 := by
  have h := Cover57.t373 (g 7) (g 15) (g 39) (g 1028) (g 1027) (g 1036) (g 1035) (g 1033) (g 1162) (g 1165) (g 1166) (g 1098) (g 1102) (g 1101) (g 335)
  rw [d374.2.1,d374.2.2.1]
  simp only [p374,total,cut,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero,Bool.xor_comm] at *
  omega
theorem cover374 (g : Graph) (hd : 683≤edgeCount g) (hc : SquareFree g) (hs : Syndrome w374 g) :
    (p374.filter fun e => !(g e)).length ≤ 4 ∧ HitsEmpties g (p374.filter fun e => !(g e)) :=
  smallCover _ _ d374.1 price374 g hd hc hs
theorem excludes374 (h4 : NoSmallEmptyCover) (g : Graph) (hd : 683≤edgeCount g) (hc : SquareFree g) :
    ¬Syndrome w374 g := exclusion _ _ d374.2.2.2 d374.1 price374 h4 g hd hc
def priced374 : Priced := ⟨374,w374,p374,d374.2.2.2,cover374⟩

#print axioms cover374
#print axioms excludes374
end Cover57
