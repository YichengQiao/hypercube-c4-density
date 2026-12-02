import TargetWedge

namespace Physical57
open Wedge56 Target56
set_option maxRecDepth 60000
set_option maxHeartbeats 4000000

private theorem squarePrice (G : Graph) (q : Face) :
    total (corners q) (wedge G) + 1 + opposite G q =
      occupancy G q + blank G q + full G q := by
  rcases q with ⟨a,b,c,d⟩
  cases h1 : G a <;> cases h2 : G b <;> cases h3 : G c <;> cases h4 : G d <;>
    simp [blank,opposite,occupancy,boundary,corners,wedge,full,total,h1,h2,h3,h4]

/-- Exact physical double count, with both fully occupied and empty faces retained. -/
theorem masterIdentity (G : Graph) :
    3 * countEdges G + total vertices (fun v => charge (degree G v)) + total faces (opposite G) =
      2048 + total faces (blank G) + countFull G := by
  let vw := fun v => total (pairs (star v)) (wedge G)
  have V : ∀v, vw v + 15 = charge (degree G v) + 5*degree G v := by
    intro v
    have d := sizeBound G (star v)
    change degree G v ≤ (star v).length at d
    have d' : degree G v<9 := by simpa [star,axes] using Nat.lt_succ_of_le d
    have tab : ∀ i : Fin 9, tri i.val + 15 = charge i.val + 5*i.val := by decide
    change total (pairs (star v)) (wedge G) + 15 = _
    rw [vertexPairs]
    exact tab ⟨degree G v,d'⟩
  have hv := eqTotal vertices _ _ (fun v _ => V v)
  rw [plusTotal,plusTotal,constantTotal,timesTotal] at hv
  have hs := eqTotal faces _ _ (fun q h => squarePrice G q)
  rw [plusTotal,plusTotal,plusTotal,plusTotal,constantTotal] at hs
  let bit := fun e => (G e).toNat
  have hh := sumPerm bit hands
  have hi := sumPerm bit incidences
  have hw := sumPerm (wedge G) allCorners
  change total (vertices.flatMap star) bit = total (edges.flatMap fun e => List.replicate 2 e) bit at hh
  rw [sumFlat,repeated] at hh hi
  rw [sumFlat,sumFlat] at hw
  change total vertices (degree G) = 2*countEdges G at hh
  change total faces (occupancy G) = 7*countEdges G at hi
  change total faces (fun q => total (corners q) (wedge G)) = total vertices vw at hw
  have fl : faces.length=1792 := by decide
  have vl : vertices.length=256 := by decide
  rw [fl,hw,hi] at hs
  rw [vl,hh] at hv
  unfold countFull
  omega

theorem unionBalance (U : Graph) (r : Nat) (he : countEdges U = 683 + r)
    (hz : total faces (blank U) = 0) :
    total vertices (fun v => charge (degree U v)) + total faces (opposite U) +
        3*r + 1 = countFull U := by
  have h := masterIdentity U
  rw [he,hz] at h
  omega

#print axioms Physical57.masterIdentity
#print axioms Physical57.unionBalance
end Physical57
