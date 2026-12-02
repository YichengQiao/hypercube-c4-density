import Filtered401

namespace Physical57.Row401
open Wedge56 Target56
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

def high (d : Nat) := if d=8 then 3 else if d=7 then 1 else 0
def bad (g : Graph) (f : Face) := (oddFace g f == oddFace t f).toNat
def rawScore (g : Graph) : Int :=
  let u := unionG t g
  (total doubles (full u) : Int)
    - 3 * (total (edges.filter t) (missing t g) : Int)
    - (total keptOpps (opposite u) : Int)
    - (total keptVertices (fun v => high (degree u v)) : Int)
    - 27 * (total keptFree (full g) : Int)
    - 27 * (total keptParity (bad g) : Int)

/-- The physical graph supplies its edge bits unchanged to the finite optimization. -/
theorem score_positive (g : Graph) (hs : syndrome t g)
    (hf : ∀ f ∈ faces, full g f = 0) (he : 683 ≤ countEdges g) :
    1 ≤ rawScore g := by
  let u := unionG t g
  have need := (project t g hs hf he).1
  change total ends (fun v => charge (degree u v)) + total meeting (opposite u) +
      3 * total edges (missing t g) + 1 ≤ total doubles (full u) at need
  have hm := keepZero edges t (missing t g) (by
    intro e _ ht
    simp [missing,ht])
  have hO := discard meeting labelOpp.contains (opposite u)
  have hV := discard ends labelVertices.contains (fun v => charge (degree u v))
  have cheap (d : Nat) : high d ≤ charge d := by
    by_cases h : d=8
    · subst d; decide
    by_cases k : d=7
    · subst d; decide
    simp [high,h,k]
  have hH := leTotal keptVertices (fun v => high (degree u v))
    (fun v => charge (degree u v)) (fun v _ => cheap _)
  have hc := eqTotal keptFree (full g) (fun _ => 0) (fun f h =>
    hf f (List.mem_filter.mp h).1)
  have hp := eqTotal keptParity (bad g) (fun _ => 0) (by
    intro f h
    have s := hs f (List.mem_filter.mp h).1
    cases ht : oddFace t f <;> simp_all [bad])
  rw [constantTotal,Nat.zero_mul] at hp hc
  change total keptOpps (opposite u) ≤ total meeting (opposite u) at hO
  change total keptVertices (fun v => charge (degree u v)) ≤
    total ends (fun v => charge (degree u v)) at hV
  unfold rawScore
  rw [hc,hp]
  change 1 ≤ (total doubles (full u) : Int) - 3 * (total (edges.filter t) (missing t g) : Int) -
    (total keptOpps (opposite u) : Int) - (total keptVertices (fun v => high (degree u v)) : Int) -
    27 * (0:Nat) - 27 * (0:Nat)
  omega

#print axioms Physical57.Row401.score_positive
end Physical57.Row401


