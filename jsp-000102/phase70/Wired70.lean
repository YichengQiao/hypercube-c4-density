import Wire70
import Four70
namespace Wired70
open Arms70
set_option maxRecDepth 12000

def mapFor (b : Holes68.Board) : Charges70.Wire :=
  ((wires.find? (fun r => r.1 == b.id)).map Prod.snd).getD ⟨#[],[]⟩

theorem checked : (Four70.cases.all fun b => wired b (mapFor b)) = true := by
  native_decide

/-- No low room and pair of joining sets on the physical sites can pass
    the square tests and the slot-deficit budgets of this chart. -/
theorem noExtension (b : Holes68.Board) (h : b ∈ Four70.cases) (a : Charges70.Bits) :
    ¬accepts b a := by
  intro candidate
  have hcheck := List.all_eq_true.mp checked b h
  obtain ⟨v,hv⟩ := lifts b (mapFor b) hcheck a candidate
  exact Four70.allFullUnsat b h v hv

#print axioms noExtension
end Wired70
