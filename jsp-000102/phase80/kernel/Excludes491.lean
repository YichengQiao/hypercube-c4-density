import Link491
import L81SpinCertificate

namespace Physical57.Row491
open Wedge56
/-- A 683-edge physical graph without a complete coordinate square cannot have the
represented 53-square syndrome. No assumption on directions or empty-face covers. -/
theorem excludes_atLeast (g : Graph) (he : 683 ≤ countEdges g)
    (hf : ∀ f ∈ faces, full g f = 0) : ¬ syndrome t g := by
  intro hs
  have pos := score_positive g hs hf he
  have nonpos := Spin491.score_nonpositive g
  rw [physicalScore g] at nonpos
  omega

theorem excludes (g : Graph) (he : countEdges g = 683)
    (hf : ∀ f ∈ faces, full g f = 0) : ¬ syndrome t g :=
  excludes_atLeast g (by omega) hf

#print axioms Physical57.Row491.excludes
end Physical57.Row491


