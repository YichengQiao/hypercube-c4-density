import Templates
namespace Cover57
open Row353
set_option maxHeartbeats 5000000
set_option maxRecDepth 100000
def w2064 : Graph := Nat.testBit 0x40000000000000000000000000000000000000000000000000000000000000002060021a000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008098000000040080
def p2064 : List Nat := [7,18,51,52,63,1026,1059,1060,1065,1077,1078,1085,1342]
private theorem d2064 : Geom w2064 p2064 ∧ links w2064=[(1057,1065),(1026,1057),(1059,1057),(18,51),(1026,1059),(1060,1057),(18,52),(1026,1060),(52,51),(1060,1059),(1077,1085),(1057,1077),(1065,1085),(1057,1078),(1078,1077),(1085,1342),(55,63),(1057,55),(1065,63),(7,1026),(18,55),(55,51),(55,52),(55,1077),(63,1085),(55,1078)] ∧
    supportOf w2064=[1057,1065,18,1026,51,1059,52,1060,1077,1085,1078,1342,7,55,63] ∧ p2064.all physicalEdges.contains=true := by unfold Geom; decide +kernel
private theorem price2064 (g : Graph) :
    total (links w2064) (cut g) + 2*total p2064 (fun e => !(g e)) ≤
    3*total (supportOf w2064) (fun e => !(g e))+10 := by
  have h := Cover57.t373 (g 1085) (g 1077) (g 1342) (g 63) (g 1065) (g 55) (g 1057) (g 1078) (g 18) (g 51) (g 52) (g 1059) (g 1060) (g 1026) (g 7)
  rw [d2064.2.1,d2064.2.2.1]
  simp only [p2064,total,cut,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero,Bool.xor_comm] at *
  omega
theorem cover2064 (g : Graph) (hd : 683≤edgeCount g) (hc : SquareFree g) (hs : Syndrome w2064 g) :
    (p2064.filter fun e => !(g e)).length ≤ 4 ∧ HitsEmpties g (p2064.filter fun e => !(g e)) :=
  smallCover _ _ d2064.1 price2064 g hd hc hs
theorem excludes2064 (h4 : NoSmallEmptyCover) (g : Graph) (hd : 683≤edgeCount g) (hc : SquareFree g) :
    ¬Syndrome w2064 g := exclusion _ _ d2064.2.2.2 d2064.1 price2064 h4 g hd hc
def priced2064 : Priced := ⟨2064,w2064,p2064,d2064.2.2.2,cover2064⟩

#print axioms cover2064
#print axioms excludes2064
end Cover57
