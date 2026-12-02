import Templates
namespace Cover57
open Row353
set_option maxHeartbeats 5000000
set_option maxRecDepth 100000
def w3433 : Graph := Nat.testBit 0x600000006080008c8e00000000000000100000001000000002
def p3433 : List Nat := [1,36,68,129,135,138,139,143,159,165,166,197,198]
private theorem d3433 : Geom w3433 p3433 ∧ links w3433=[(130,138),(130,129),(131,139),(131,129),(131,130),(139,138),(1,129),(130,36),(131,68),(130,165),(131,197),(36,165),(68,197),(130,166),(131,198),(36,166),(68,198),(166,165),(198,197),(135,143),(135,129),(143,159),(135,130),(143,138),(135,131),(143,139)] ∧
    supportOf w3433=[1,129,130,138,131,139,36,68,165,197,166,198,135,143,159] ∧ p3433.all physicalEdges.contains=true := by unfold Geom; decide +kernel
private theorem price3433 (g : Graph) :
    total (links w3433) (cut g) + 2*total p3433 (fun e => !(g e)) ≤
    3*total (supportOf w3433) (fun e => !(g e))+10 := by
  have h := Cover57.t353 (g 143) (g 135) (g 159) (g 138) (g 139) (g 129) (g 130) (g 131) (g 1) (g 36) (g 165) (g 166) (g 68) (g 197) (g 198)
  rw [d3433.2.1,d3433.2.2.1]
  simp only [p3433,total,cut,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero,Bool.xor_comm] at *
  omega
theorem cover3433 (g : Graph) (hd : 683≤edgeCount g) (hc : SquareFree g) (hs : Syndrome w3433 g) :
    (p3433.filter fun e => !(g e)).length ≤ 4 ∧ HitsEmpties g (p3433.filter fun e => !(g e)) :=
  smallCover _ _ d3433.1 price3433 g hd hc hs
theorem excludes3433 (h4 : NoSmallEmptyCover) (g : Graph) (hd : 683≤edgeCount g) (hc : SquareFree g) :
    ¬Syndrome w3433 g := exclusion _ _ d3433.2.2.2 d3433.1 price3433 h4 g hd hc
def priced3433 : Priced := ⟨3433,w3433,p3433,d3433.2.2.2,cover3433⟩

#print axioms cover3433
#print axioms excludes3433
end Cover57
