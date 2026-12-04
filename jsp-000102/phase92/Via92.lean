import Bridge91
import AllMix92

namespace Via92
open Core75 Fold75 Degree75 Bound75 Repair75

/-- Remaining translation obligation, supplied by the paper and generators. -/
def covered (g r:Graph)(k:Axis):Prop:=
  edgeCount g=683 → delta r g=3 → delta g r=1 → Bridge91.row g r k →
    ∃ i:Fin 64,∃ v:Nat→Bool,MixKernel92.Model (MixKernel92.board i).1 (MixKernel92.board i).2 v

theorem four (g r:Graph)(f:free g)(k:Axis)(b:agrees g r k)(o:oddShores r k)
    (l:delta g r+delta r g≤4)(proofOfCoverage:covered g r k):
    edgeCount g≤682:=by
  apply Bridge91.upper g r f k b o l
  intro n m a t
  obtain ⟨i,v,q⟩:=proofOfCoverage n m a t
  exact MixKernel92.all i v q

#print axioms four
end Via92
