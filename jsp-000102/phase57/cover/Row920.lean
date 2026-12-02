import Templates
namespace Cover57
open Row353
set_option maxHeartbeats 5000000
set_option maxRecDepth 100000
def w920 : Graph := Nat.testBit 0x80000000000000000000000000000000000000000000000000c0000000c000002c2e00000000000000100000001000000002
def p920 : List Nat := [1,36,68,129,133,138,139,141,166,167,198,199,399]
private theorem d920 : Geom w920 p920 ∧ links w920=[(130,138),(130,129),(131,139),(131,129),(131,130),(139,138),(1,129),(130,36),(131,68),(133,141),(133,129),(133,130),(141,138),(133,131),(141,139),(130,166),(131,198),(36,166),(68,198),(130,167),(131,199),(36,167),(68,199),(141,399),(167,166),(199,198)] ∧
    supportOf w920=[1,129,130,138,131,139,36,68,133,141,166,198,167,199,399] ∧ p920.all physicalEdges.contains=true := by unfold Geom; decide +kernel
private theorem price920 (g : Graph) :
    total (links w920) (cut g) + 2*total p920 (fun e => !(g e)) ≤
    3*total (supportOf w920) (fun e => !(g e))+10 := by
  have h := Cover57.t353 (g 141) (g 133) (g 399) (g 138) (g 139) (g 129) (g 130) (g 131) (g 1) (g 36) (g 166) (g 167) (g 68) (g 198) (g 199)
  rw [d920.2.1,d920.2.2.1]
  simp only [p920,total,cut,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero,Bool.xor_comm] at *
  omega
theorem cover920 (g : Graph) (hd : 683≤edgeCount g) (hc : SquareFree g) (hs : Syndrome w920 g) :
    (p920.filter fun e => !(g e)).length ≤ 4 ∧ HitsEmpties g (p920.filter fun e => !(g e)) :=
  smallCover _ _ d920.1 price920 g hd hc hs
theorem excludes920 (h4 : NoSmallEmptyCover) (g : Graph) (hd : 683≤edgeCount g) (hc : SquareFree g) :
    ¬Syndrome w920 g := exclusion _ _ d920.2.2.2 d920.1 price920 h4 g hd hc
def priced920 : Priced := ⟨920,w920,p920,d920.2.2.2,cover920⟩

#print axioms cover920
#print axioms excludes920
end Cover57
