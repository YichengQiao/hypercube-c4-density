import Templates
namespace Cover57
open Row353
set_option maxHeartbeats 5000000
set_option maxRecDepth 100000
def w376 : Graph := Nat.testBit 0x600000006000008c8e00000000000000100000001000008002
def p376 : List Nat := [1,15,36,68,129,135,138,139,143,165,166,197,198]
private theorem d376 : Geom w376 p376 ∧ links w376=[(130,138),(130,129),(131,139),(131,129),(131,130),(139,138),(1,129),(130,36),(131,68),(130,165),(131,197),(36,165),(68,197),(130,166),(131,198),(36,166),(68,198),(166,165),(198,197),(135,143),(135,129),(135,130),(143,138),(135,131),(143,139),(15,143)] ∧
    supportOf w376=[1,129,130,138,131,139,36,68,165,197,166,198,15,135,143] ∧ p376.all physicalEdges.contains=true := by unfold Geom; decide +kernel
private theorem price376 (g : Graph) :
    total (links w376) (cut g) + 2*total p376 (fun e => !(g e)) ≤
    3*total (supportOf w376) (fun e => !(g e))+10 := by
  have h := Cover57.t353 (g 143) (g 135) (g 15) (g 138) (g 139) (g 129) (g 130) (g 131) (g 1) (g 36) (g 165) (g 166) (g 68) (g 197) (g 198)
  rw [d376.2.1,d376.2.2.1]
  simp only [p376,total,cut,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero,Bool.xor_comm] at *
  omega
theorem cover376 (g : Graph) (hd : 683≤edgeCount g) (hc : SquareFree g) (hs : Syndrome w376 g) :
    (p376.filter fun e => !(g e)).length ≤ 4 ∧ HitsEmpties g (p376.filter fun e => !(g e)) :=
  smallCover _ _ d376.1 price376 g hd hc hs
theorem excludes376 (h4 : NoSmallEmptyCover) (g : Graph) (hd : 683≤edgeCount g) (hc : SquareFree g) :
    ¬Syndrome w376 g := exclusion _ _ d376.2.2.2 d376.1 price376 h4 g hd hc
def priced376 : Priced := ⟨376,w376,p376,d376.2.2.2,cover376⟩

#print axioms cover376
#print axioms excludes376
end Cover57
