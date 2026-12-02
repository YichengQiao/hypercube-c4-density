import Templates
namespace Cover57
open Row353
set_option maxHeartbeats 5000000
set_option maxRecDepth 100000
def w922 : Graph := Nat.testBit 0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e000000000000000e0000000000000181c8202
def p922 : List Nat := [1,9,15,18,27,28,85,86,87,149,150,151,658]
private theorem d922 : Geom w922 p922 ∧ links w922=[(1,9),(1,18),(19,27),(1,19),(9,27),(19,18),(20,28),(1,20),(9,28),(20,18),(20,19),(28,27),(19,85),(20,149),(150,658),(19,86),(20,150),(86,85),(150,149),(15,9),(19,87),(20,151),(87,85),(151,149),(87,86),(151,150)] ∧
    supportOf w922=[1,9,18,658,19,27,20,28,85,149,86,150,15,87,151] ∧ p922.all physicalEdges.contains=true := by unfold Geom; decide +kernel
private theorem price922 (g : Graph) :
    total (links w922) (cut g) + 2*total p922 (fun e => !(g e)) ≤
    3*total (supportOf w922) (fun e => !(g e))+10 := by
  have h := Cover57.t373 (g 9) (g 1) (g 15) (g 27) (g 28) (g 19) (g 20) (g 18) (g 85) (g 86) (g 87) (g 149) (g 151) (g 150) (g 658)
  rw [d922.2.1,d922.2.2.1]
  simp only [p922,total,cut,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero,Bool.xor_comm] at *
  omega
theorem cover922 (g : Graph) (hd : 683≤edgeCount g) (hc : SquareFree g) (hs : Syndrome w922 g) :
    (p922.filter fun e => !(g e)).length ≤ 4 ∧ HitsEmpties g (p922.filter fun e => !(g e)) :=
  smallCover _ _ d922.1 price922 g hd hc hs
theorem excludes922 (h4 : NoSmallEmptyCover) (g : Graph) (hd : 683≤edgeCount g) (hc : SquareFree g) :
    ¬Syndrome w922 g := exclusion _ _ d922.2.2.2 d922.1 price922 h4 g hd hc
def priced922 : Priced := ⟨922,w922,p922,d922.2.2.2,cover922⟩

#print axioms cover922
#print axioms excludes922
end Cover57
