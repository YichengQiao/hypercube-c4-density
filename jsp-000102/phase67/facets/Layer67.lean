import Columns67
import Tripod67
import Measure67
namespace Layer67
open Facet67 Shore67
abbrev Four := Columns67.Four

def horizontal (G : Layers) := Columns67.edgeCount (G false) + Columns67.edgeCount (G true)

private theorem oneShore (G : Layers) (l : Bool) (b : Fin 2) :
    Measure67.sumD G (shore l b) = Columns67.shoreDegree (G l) b.val := by
  simp [Measure67.sumD,Measure67.sumOn,shore,Columns67.shoreDegree,Columns67.sumOn,Function.comp_def]

theorem twice (G : Layers) (ok : Tripod67.Consistent G) :
    Measure67.sumD G allSites = 2 * horizontal G := by
  have a := Columns67.shore_eq (G false) (ok false)
  have b := Columns67.shore_eq (G true) (ok true)
  have split : Measure67.sumD G allSites =
      Measure67.sumD G (shore false 0) + Measure67.sumD G (shore false 1) +
      Measure67.sumD G (shore true 0) + Measure67.sumD G (shore true 1) := by
    unfold Measure67.sumD allSites
    simp only [Measure67.append, Nat.add_assoc]
  rw [split]; simp only [oneShore]
  unfold horizontal Columns67.edgeCount at *
  change Columns67.shoreDegree (G false) 0 + Columns67.shoreDegree (G false) 1 +
         Columns67.shoreDegree (G true) 0 + Columns67.shoreDegree (G true) 1 = _
  omega

/-- The physical Q7 facet tariff. The only numerical premise is the cited one-shore Q6
    price. Graph incidence, square exclusions and the actual count of holes are explicit. -/
theorem facetPrice (G : Layers) (H : V → Bool) (co : Tripod67.Consistent G)
    (sq : ∀ l, SquareFree (G l)) (vert : Tripod67.VerticalClean G H)
    (zhou : ∀ l b, Measure67.sumP G (shore l b) ≤ 792) :
    7 * horizontal G ≤ 13 * Measure67.holes H + 1592 := by
  obtain ⟨mass,total,edges,cost⟩ := Measure67.budgets G H
  exact Facet67.trade _ _ _ _ mass total (edges.trans (twice G co))
    (cost ▸ Measure67.fourShorePrice _ zhou) (Tripod67.physicalPairBound G H co sq vert)

/-- Four actual Q6 sheets, read as two Q7 facets perpendicular to a chosen light
    axis. Only the six common directions enter the count of 510. A gives 85 in each. -/
theorem profileA (G : Four) (H : Bool → V → Bool) (s : Bool)
    (co : ∀ t, Tripod67.Consistent (G t))
    (sq : ∀ t l, SquareFree (G t l))
    (vert : ∀ t, Tripod67.VerticalClean (G t) (H t))
    (lights : ∀ i, Columns67.direction G i = 85)
    (q6 : ∀ t l, Columns67.edgeCount (G t l) ≤ 132)
    (zhou : ∀ t l b, Measure67.sumP (G t) (shore l b) ≤ 792) :
    11 ≤ Measure67.holes (H s) := by
  have four := Columns67.four510 G lights
  have lb : 246 ≤ horizontal (G s) := by
    cases s <;> unfold horizontal <;>
      have x := q6 false false <;> have y := q6 false true <;>
      have u := q6 true false <;> have v := q6 true true <;> omega
  obtain ⟨mass,total,edges,cost⟩ := Measure67.budgets (G s) (H s)
  have de := edges.trans (twice _ (co s))
  exact Facet67.eleven _ _ (sq s) _ mass total (by omega)
    (cost ▸ Measure67.fourShorePrice _ (zhou s)) (Tripod67.physicalPairBound _ _ (co s) (sq s) (vert s))

#print axioms twice
#print axioms facetPrice
#print axioms profileA
end Layer67
