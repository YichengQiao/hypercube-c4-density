import Templates
namespace Cover57
open Row353
set_option maxHeartbeats 5000000
set_option maxRecDepth 100000
def w2063 : Graph := Nat.testBit 0x68000000000000000000000068000014160000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080000000000000000000008280
def p2063 : List Nat := [7,9,15,103,1025,1034,1036,1059,1061,1062,1155,1157,1158]
private theorem d2063 : Geom w2063 p2063 ∧ links w2063=[(1026,1034),(1026,1025),(1026,1059),(1028,1036),(1028,1025),(1028,1026),(1036,1034),(1028,1155),(1026,1061),(1061,1059),(1157,1155),(1028,1157),(1026,1062),(1062,1059),(1158,1155),(1028,1158),(1062,1061),(1158,1157),(7,15),(7,1025),(15,9),(7,1026),(15,1034),(1059,103),(7,1028),(15,1036)] ∧
    supportOf w2063=[9,1025,1026,1034,1059,1155,1028,1036,1061,1157,1062,1158,7,15,103] ∧ p2063.all physicalEdges.contains=true := by unfold Geom; decide +kernel
private theorem price2063 (g : Graph) :
    total (links w2063) (cut g) + 2*total p2063 (fun e => !(g e)) ≤
    3*total (supportOf w2063) (fun e => !(g e))+10 := by
  have h := Cover57.t373 (g 15) (g 7) (g 9) (g 1036) (g 1034) (g 1028) (g 1026) (g 1025) (g 1155) (g 1157) (g 1158) (g 1061) (g 1062) (g 1059) (g 103)
  rw [d2063.2.1,d2063.2.2.1]
  simp only [p2063,total,cut,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero,Bool.xor_comm] at *
  omega
theorem cover2063 (g : Graph) (hd : 683≤edgeCount g) (hc : SquareFree g) (hs : Syndrome w2063 g) :
    (p2063.filter fun e => !(g e)).length ≤ 4 ∧ HitsEmpties g (p2063.filter fun e => !(g e)) :=
  smallCover _ _ d2063.1 price2063 g hd hc hs
theorem excludes2063 (h4 : NoSmallEmptyCover) (g : Graph) (hd : 683≤edgeCount g) (hc : SquareFree g) :
    ¬Syndrome w2063 g := exclusion _ _ d2063.2.2.2 d2063.1 price2063 h4 g hd hc
def priced2063 : Priced := ⟨2063,w2063,p2063,d2063.2.2.2,cover2063⟩

#print axioms cover2063
#print axioms excludes2063
end Cover57
