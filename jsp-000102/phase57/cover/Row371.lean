import Templates
namespace Cover57
open Row353
set_option maxHeartbeats 5000000
set_option maxRecDepth 100000
def w371 : Graph := Nat.testBit 0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000600000006000008c8e00000000000000100000001000000002
def p371 : List Nat := [1,36,68,129,135,138,139,143,165,166,197,198,655]
private theorem d371 : Geom w371 p371 ∧ links w371=[(130,138),(130,129),(131,139),(131,129),(131,130),(139,138),(1,129),(130,36),(131,68),(130,165),(131,197),(36,165),(68,197),(130,166),(131,198),(36,166),(68,198),(166,165),(198,197),(135,143),(135,129),(135,130),(143,138),(135,131),(143,139),(143,655)] ∧
    supportOf w371=[1,129,130,138,131,139,36,68,165,197,166,198,135,143,655] ∧ p371.all physicalEdges.contains=true := by unfold Geom; decide +kernel
private theorem price371 (g : Graph) :
    total (links w371) (cut g) + 2*total p371 (fun e => !(g e)) ≤
    3*total (supportOf w371) (fun e => !(g e))+10 := by
  have h := Cover57.t353 (g 143) (g 135) (g 655) (g 138) (g 139) (g 129) (g 130) (g 131) (g 1) (g 36) (g 165) (g 166) (g 68) (g 197) (g 198)
  rw [d371.2.1,d371.2.2.1]
  simp only [p371,total,cut,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero,Bool.xor_comm] at *
  omega
theorem cover371 (g : Graph) (hd : 683≤edgeCount g) (hc : SquareFree g) (hs : Syndrome w371 g) :
    (p371.filter fun e => !(g e)).length ≤ 4 ∧ HitsEmpties g (p371.filter fun e => !(g e)) :=
  smallCover _ _ d371.1 price371 g hd hc hs
theorem excludes371 (h4 : NoSmallEmptyCover) (g : Graph) (hd : 683≤edgeCount g) (hc : SquareFree g) :
    ¬Syndrome w371 g := exclusion _ _ d371.2.2.2 d371.1 price371 h4 g hd hc
def priced371 : Priced := ⟨371,w371,p371,d371.2.2.2,cover371⟩

#print axioms cover371
#print axioms excludes371
end Cover57
