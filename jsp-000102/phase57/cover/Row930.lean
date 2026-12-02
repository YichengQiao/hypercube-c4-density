import Templates
namespace Cover57
open Row353
set_option maxHeartbeats 5000000
set_option maxRecDepth 100000
def w930 : Graph := Nat.testBit 0x400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e000000000000000e0000000000000181c8202
def p930 : List Nat := [1,9,15,18,27,28,85,86,87,149,150,151,1170]
private theorem d930 : Geom w930 p930 ∧ links w930=[(1,9),(1,18),(19,27),(1,19),(9,27),(19,18),(20,28),(1,20),(9,28),(20,18),(20,19),(28,27),(19,85),(20,149),(19,86),(20,150),(86,85),(150,149),(15,9),(151,1170),(19,87),(20,151),(87,85),(151,149),(87,86),(151,150)] ∧
    supportOf w930=[1,9,18,1170,19,27,20,28,85,149,86,150,15,87,151] ∧ p930.all physicalEdges.contains=true := by unfold Geom; decide +kernel
private theorem price930 (g : Graph) :
    total (links w930) (cut g) + 2*total p930 (fun e => !(g e)) ≤
    3*total (supportOf w930) (fun e => !(g e))+10 := by
  have h := Cover57.t373 (g 9) (g 1) (g 15) (g 27) (g 28) (g 19) (g 20) (g 18) (g 85) (g 86) (g 87) (g 149) (g 150) (g 151) (g 1170)
  rw [d930.2.1,d930.2.2.1]
  simp only [p930,total,cut,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero,Bool.xor_comm] at *
  omega
theorem cover930 (g : Graph) (hd : 683≤edgeCount g) (hc : SquareFree g) (hs : Syndrome w930 g) :
    (p930.filter fun e => !(g e)).length ≤ 4 ∧ HitsEmpties g (p930.filter fun e => !(g e)) :=
  smallCover _ _ d930.1 price930 g hd hc hs
theorem excludes930 (h4 : NoSmallEmptyCover) (g : Graph) (hd : 683≤edgeCount g) (hc : SquareFree g) :
    ¬Syndrome w930 g := exclusion _ _ d930.2.2.2 d930.1 price930 h4 g hd hc
def priced930 : Priced := ⟨930,w930,p930,d930.2.2.2,cover930⟩

#print axioms cover930
#print axioms excludes930
end Cover57
