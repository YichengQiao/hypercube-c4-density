import Templates
namespace Cover57
open Row353
set_option maxHeartbeats 5000000
set_option maxRecDepth 100000
def w2058 : Graph := Nat.testBit 0xe000000000000000e0000000800000181c0602
def p2058 : List Nat := [1,9,10,18,27,28,55,85,86,87,149,150,151]
private theorem d2058 : Geom w2058 p2058 ∧ links w2058=[(1,9),(1,18),(10,9),(19,27),(1,19),(9,27),(19,18),(20,28),(1,20),(9,28),(20,18),(20,19),(28,27),(19,85),(20,149),(19,86),(20,150),(86,85),(150,149),(18,55),(19,87),(20,151),(87,85),(151,149),(87,86),(151,150)] ∧
    supportOf w2058=[1,9,10,18,19,27,20,28,85,149,86,150,55,87,151] ∧ p2058.all physicalEdges.contains=true := by unfold Geom; decide +kernel
private theorem price2058 (g : Graph) :
    total (links w2058) (cut g) + 2*total p2058 (fun e => !(g e)) ≤
    3*total (supportOf w2058) (fun e => !(g e))+10 := by
  have h := Cover57.t353 (g 9) (g 1) (g 10) (g 27) (g 28) (g 18) (g 19) (g 20) (g 55) (g 85) (g 86) (g 87) (g 149) (g 150) (g 151)
  rw [d2058.2.1,d2058.2.2.1]
  simp only [p2058,total,cut,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero,Bool.xor_comm] at *
  omega
theorem cover2058 (g : Graph) (hd : 683≤edgeCount g) (hc : SquareFree g) (hs : Syndrome w2058 g) :
    (p2058.filter fun e => !(g e)).length ≤ 4 ∧ HitsEmpties g (p2058.filter fun e => !(g e)) :=
  smallCover _ _ d2058.1 price2058 g hd hc hs
theorem excludes2058 (h4 : NoSmallEmptyCover) (g : Graph) (hd : 683≤edgeCount g) (hc : SquareFree g) :
    ¬Syndrome w2058 g := exclusion _ _ d2058.2.2.2 d2058.1 price2058 h4 g hd hc
def priced2058 : Priced := ⟨2058,w2058,p2058,d2058.2.2.2,cover2058⟩

#print axioms cover2058
#print axioms excludes2058
end Cover57
