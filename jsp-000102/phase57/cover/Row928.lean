import Templates
namespace Cover57
open Row353
set_option maxHeartbeats 5000000
set_option maxRecDepth 100000
def w928 : Graph := Nat.testBit 0x600000006000001c1e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000800000000000000000800000008000000002
def p928 : List Nat := [1,39,71,143,1025,1028,1034,1035,1036,1061,1062,1093,1094]
private theorem d928 : Geom w928 p928 ∧ links w928=[(1026,1034),(1026,1025),(1027,1035),(1027,1025),(1027,1026),(1035,1034),(1028,1036),(1028,1025),(1028,1026),(1036,1034),(1028,1027),(1036,1035),(1026,1061),(1027,1093),(1026,1062),(1027,1094),(1062,1061),(1094,1093),(1,1025),(1026,39),(1027,71),(1036,143),(39,1061),(71,1093),(39,1062),(71,1094)] ∧
    supportOf w928=[1,1025,1026,1034,1027,1035,1028,1036,1061,1093,1062,1094,39,71,143] ∧ p928.all physicalEdges.contains=true := by unfold Geom; decide +kernel
private theorem price928 (g : Graph) :
    total (links w928) (cut g) + 2*total p928 (fun e => !(g e)) ≤
    3*total (supportOf w928) (fun e => !(g e))+10 := by
  have h := Cover57.t353 (g 1036) (g 1028) (g 143) (g 1034) (g 1035) (g 1025) (g 1026) (g 1027) (g 1) (g 39) (g 1061) (g 1062) (g 71) (g 1093) (g 1094)
  rw [d928.2.1,d928.2.2.1]
  simp only [p928,total,cut,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero,Bool.xor_comm] at *
  omega
theorem cover928 (g : Graph) (hd : 683≤edgeCount g) (hc : SquareFree g) (hs : Syndrome w928 g) :
    (p928.filter fun e => !(g e)).length ≤ 4 ∧ HitsEmpties g (p928.filter fun e => !(g e)) :=
  smallCover _ _ d928.1 price928 g hd hc hs
theorem excludes928 (h4 : NoSmallEmptyCover) (g : Graph) (hd : 683≤edgeCount g) (hc : SquareFree g) :
    ¬Syndrome w928 g := exclusion _ _ d928.2.2.2 d928.1 price928 h4 g hd hc
def priced928 : Priced := ⟨928,w928,p928,d928.2.2.2,cover928⟩

#print axioms cover928
#print axioms excludes928
end Cover57
