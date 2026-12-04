import Stable89
namespace Six89
open Core75 Shared78 Repair75 Ledger80 Slack86 Defect80 Degree75
def tested (H:Graph):=∀g, free g→edgeCount g=683→delta g H=6→delta H g=9→
  (scaled g=8*65 ∨ scaled g=8*67)→False
theorem allowed (H g:Graph)(o:allOdd H)(sz:edgeCount H=680)(f:free g)(e:edgeCount g=683)
    (t:distance g H=15)(p:tested H)(l:Stable89.floor):
    scaled g=8*57 ∨ scaled g=8*59 ∨ scaled g=8*61 ∨ scaled g=8*63:=by
  have m:=difference g H
  let W:=xorWord g H
  have b:xorWord g W=H:=by
    funext x;unfold W xorWord;cases g x<;>cases H x<;>rfl
  have rW:M g W=extras g H:=by
    funext x;unfold M extras W xorWord;cases g x<;>cases H x<;>rfl
  have tw:=Ledger80.cost g W
  rw [b,t]at tw
  have h:=budget g W f ((parity g W).mp (by rw [b];exact o)) e
  rw [rW]at h
  unfold distance at t
  have r:delta g H=6:=by omega
  have u:edgeCount (extras g H)=6:=r
  have v:=l g f e
  obtain ⟨z,a,c,_⟩:=Parity81.physical g
  have neg:=p g f e r (by omega)
  by_cases q:scaled g=8*65 ∨ scaled g=8*67
  · exact False.elim (neg q)
  omega
#print axioms allowed
end Six89
