import Templates
namespace Cover57
open Row353
set_option maxHeartbeats 5000000
set_option maxRecDepth 100000
def w2065 : Graph := Nat.testBit 0x600000006000000c1c12020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008000000080000000000080
def p2065 : List Nat := [7,55,87,1025,1033,1036,1044,1050,1051,1077,1078,1109,1110]
private theorem d2065 : Geom w2065 p2065 ∧ links w2065=[(1025,1033),(1042,1050),(1025,1042),(1033,1050),(1043,1051),(1025,1043),(1033,1051),(1043,1042),(1051,1050),(1025,1044),(1036,1033),(1044,1042),(1044,1043),(1042,1077),(1043,1109),(1042,1078),(1043,1110),(1078,1077),(1110,1109),(7,1025),(1042,55),(1043,87),(55,1077),(87,1109),(55,1078),(87,1110)] ∧
    supportOf w2065=[1025,1033,1042,1050,1043,1051,1036,1044,1077,1109,1078,1110,7,55,87] ∧ p2065.all physicalEdges.contains=true := by unfold Geom; decide +kernel
private theorem price2065 (g : Graph) :
    total (links w2065) (cut g) + 2*total p2065 (fun e => !(g e)) ≤
    3*total (supportOf w2065) (fun e => !(g e))+10 := by
  have h := Cover57.t372 (g 7) (g 55) (g 87) (g 1044) (g 1042) (g 1043) (g 1025) (g 1050) (g 1051) (g 1033) (g 1077) (g 1078) (g 1109) (g 1110) (g 1036)
  rw [d2065.2.1,d2065.2.2.1]
  simp only [p2065,total,cut,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero,Bool.xor_comm] at *
  omega
theorem cover2065 (g : Graph) (hd : 683≤edgeCount g) (hc : SquareFree g) (hs : Syndrome w2065 g) :
    (p2065.filter fun e => !(g e)).length ≤ 4 ∧ HitsEmpties g (p2065.filter fun e => !(g e)) :=
  smallCover _ _ d2065.1 price2065 g hd hc hs
theorem excludes2065 (h4 : NoSmallEmptyCover) (g : Graph) (hd : 683≤edgeCount g) (hc : SquareFree g) :
    ¬Syndrome w2065 g := exclusion _ _ d2065.2.2.2 d2065.1 price2065 h4 g hd hc
def priced2065 : Priced := ⟨2065,w2065,p2065,d2065.2.2.2,cover2065⟩

#print axioms cover2065
#print axioms excludes2065
end Cover57
