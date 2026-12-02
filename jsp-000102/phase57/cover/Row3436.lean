import Templates
namespace Cover57
open Row353
set_option maxHeartbeats 5000000
set_option maxRecDepth 100000
def w3436 : Graph := Nat.testBit 0x600000006080008c8e00000000000000100000001000000080
def p3436 : List Nat := [7,36,68,129,135,138,139,143,159,165,166,197,198]
private theorem d3436 : Geom w3436 p3436 ∧ links w3436=[(130,138),(130,129),(131,139),(131,129),(131,130),(139,138),(130,36),(131,68),(130,165),(131,197),(36,165),(68,197),(130,166),(131,198),(36,166),(68,198),(166,165),(198,197),(135,143),(135,129),(143,159),(135,130),(143,138),(135,131),(143,139),(7,135)] ∧
    supportOf w3436=[129,130,138,131,139,36,68,165,197,166,198,7,135,143,159] ∧ p3436.all physicalEdges.contains=true := by unfold Geom; decide +kernel
private theorem price3436 (g : Graph) :
    total (links w3436) (cut g) + 2*total p3436 (fun e => !(g e)) ≤
    3*total (supportOf w3436) (fun e => !(g e))+10 := by
  have h := Cover57.t372 (g 7) (g 36) (g 68) (g 129) (g 130) (g 131) (g 135) (g 138) (g 139) (g 143) (g 165) (g 166) (g 197) (g 198) (g 159)
  rw [d3436.2.1,d3436.2.2.1]
  simp only [p3436,total,cut,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero,Bool.xor_comm] at *
  omega
theorem cover3436 (g : Graph) (hd : 683≤edgeCount g) (hc : SquareFree g) (hs : Syndrome w3436 g) :
    (p3436.filter fun e => !(g e)).length ≤ 4 ∧ HitsEmpties g (p3436.filter fun e => !(g e)) :=
  smallCover _ _ d3436.1 price3436 g hd hc hs
theorem excludes3436 (h4 : NoSmallEmptyCover) (g : Graph) (hd : 683≤edgeCount g) (hc : SquareFree g) :
    ¬Syndrome w3436 g := exclusion _ _ d3436.2.2.2 d3436.1 price3436 h4 g hd hc
def priced3436 : Priced := ⟨3436,w3436,p3436,d3436.2.2.2,cover3436⟩

#print axioms cover3436
#print axioms excludes3436
end Cover57
