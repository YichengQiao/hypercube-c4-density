import Templates
namespace Cover57
open Row353
set_option maxHeartbeats 5000000
set_option maxRecDepth 100000
def w372 : Graph := Nat.testBit 0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000600000006000008c8e00000000000000100000001000000080
def p372 : List Nat := [7,36,68,129,135,138,139,143,165,166,197,198,655]
private theorem d372 : Geom w372 p372 ∧ links w372=[(130,138),(130,129),(131,139),(131,129),(131,130),(139,138),(130,36),(131,68),(130,165),(131,197),(36,165),(68,197),(130,166),(131,198),(36,166),(68,198),(166,165),(198,197),(135,143),(135,129),(135,130),(143,138),(135,131),(143,139),(7,135),(143,655)] ∧
    supportOf w372=[129,130,138,131,139,36,68,165,197,166,198,7,135,143,655] ∧ p372.all physicalEdges.contains=true := by unfold Geom; decide +kernel
private theorem price372 (g : Graph) :
    total (links w372) (cut g) + 2*total p372 (fun e => !(g e)) ≤
    3*total (supportOf w372) (fun e => !(g e))+10 := by
  have h := Cover57.t372 (g 7) (g 36) (g 68) (g 129) (g 130) (g 131) (g 135) (g 138) (g 139) (g 143) (g 165) (g 166) (g 197) (g 198) (g 655)
  rw [d372.2.1,d372.2.2.1]
  simp only [p372,total,cut,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero,Bool.xor_comm] at *
  omega
theorem cover372 (g : Graph) (hd : 683≤edgeCount g) (hc : SquareFree g) (hs : Syndrome w372 g) :
    (p372.filter fun e => !(g e)).length ≤ 4 ∧ HitsEmpties g (p372.filter fun e => !(g e)) :=
  smallCover _ _ d372.1 price372 g hd hc hs
theorem excludes372 (h4 : NoSmallEmptyCover) (g : Graph) (hd : 683≤edgeCount g) (hc : SquareFree g) :
    ¬Syndrome w372 g := exclusion _ _ d372.2.2.2 d372.1 price372 h4 g hd hc
def priced372 : Priced := ⟨372,w372,p372,d372.2.2.2,cover372⟩

#print axioms cover372
#print axioms excludes372
end Cover57
