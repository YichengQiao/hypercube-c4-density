import Projection

namespace Physical58
open Physical57 Wedge56 Target56
set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

/-- Include the complete star of each selected vertex, preserving its actual degree. -/
def costOn (roots : Nat → Bool) (g : Graph) :=
  total (vertices.filter roots) (fun v => charge (degree g v))

private theorem faceFacts (t g : Graph) (f : Face) (hs : oddFace g f = !(oddFace t f))
    (hf : full g f = 0) :
    blank (unionG t g) f = 0 ∧
    (oddFace t f = false → blank g f = 0 ∧ opposite g f = 0) ∧
    (twiceTouched t f = false → full (unionG t g) f = 0) ∧
    (touched t f = false → opposite (unionG t g) f = 0) := by
  rcases f with ⟨a,b,c,d⟩
  let u := (· || ·)
  have tab : ∀ a b c d i j k l : Bool,
      xor (xor a b) (xor c d) = !(xor (xor i j) (xor k l)) →
      (a && b && c && d).toNat = 0 →
      (!(u i a || u j b || u k c || u l d)).toNat = 0 ∧
      (xor (xor i j) (xor k l) = false → (!(a || b || c || d)).toNat = 0 ∧
        ((a && d && !(b || c)) || (b && c && !(a || d))).toNat = 0) ∧
      (decide (2 ≤ i.toNat + (j.toNat + (k.toNat + (l.toNat + 0)))) = false →
        (u i a && u j b && u k c && u l d).toNat = 0) ∧
      (([i,j,k,l].any id) = false →
        ((u i a && u l d && !(u j b || u k c)) ||
        (u j b && u k c && !(u i a || u l d))).toNat = 0) := by decide
  exact tab (g a) (g b) (g c) (g d) (t a) (t b) (t c) (t d) hs hf

theorem project (roots : Nat → Bool) (t g : Graph) (hs : syndrome t g) (hf : ∀ f ∈ faces, full g f = 0)
    (he : 683 ≤ countEdges g) :
    costOn roots (unionG t g) +
      total (faces.filter (touched t)) (opposite (unionG t g)) +
      3 * total edges (missing t g) + 1 ≤
      total (faces.filter (twiceTouched t)) (full (unionG t g)) ∧
    costOn roots g + total (faces.filter (oddFace t)) (opposite g) + 1 ≤
      total (faces.filter (oddFace t)) (blank g) := by
  have fact := fun f h => faceFacts t g f (hs f h) (hf f h)
  have ze := eqTotal faces (blank (unionG t g)) (fun _ => 0) (fun f h => (fact f h).1)
  rw [constantTotal] at ze
  simp only [Nat.zero_mul] at ze
  have bu := masterIdentity (unionG t g)
  rw [edgeUnion,ze] at bu
  have zeroFull := eqTotal faces (full g) (fun _ => 0) hf
  rw [constantTotal,Nat.zero_mul] at zeroFull
  have bg := masterIdentity g
  unfold countFull at bg
  rw [zeroFull] at bg
  have lu := discard vertices roots (fun v => charge (degree (unionG t g) v))
  have lg := discard vertices roots (fun v => charge (degree g v))
  unfold costOn
  rw [keepZero _ _ _ (fun f h => (fact f h).2.2.2),
      keepZero _ _ _ (fun f h => (fact f h).2.2.1),
      keepZero _ _ _ (fun f h hf => ((fact f h).2.1 hf).2),
      keepZero _ _ _ (fun f h hf => ((fact f h).2.1 hf).1)]
  unfold countFull at bu
  omega

#print axioms Physical58.project
end Physical58
