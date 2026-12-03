import Facet80
namespace Q481
open Light71 Boundary69 QuarterCuts69 Full62
set_option maxHeartbeats 1200000

/-- External finite matching input for the three remaining 38/39 spectra.
    Includes both phase80/extra and the final q4 sweep. -/
def last39 :=
  ∀ g h i j k s, h≠j → i≠j → h≠k → i≠k → j≠k →
    Columns73.data g h i s → interior g h i s=246 →
    joins g i j s=38 → joins g i k s=39 →
    (∀ l, h≠l → i≠l → j≠l → k≠l → 41≤joins g i l s) →
    Joint73.Refutation (Frame72.board g h i s) 85 [] [] []

theorem separate (prev:Profile74.Finite)
    (f38:Facet80.checked 38) (f39:Facet80.low39) (last:last39)
    (g:Graph) (ok:free g) (h i j k:Axis) (ne:h≠i ∧ h≠j ∧ i≠j)
    (hk:h≠k) (ik:i≠k) (jk:j≠k) (s:Bool) (A:Paper70.ProfileA g h)
    (heavy:joins g i h s=51) (p:interior g h i s=246)
    (q:joins g i j s=38) : 40≤joins g i k s := by
  have lo := Facet80.unique prev f38 g ok h i j k ne hk ik jk s A heavy p q
  have impossible : joins g i k s ≠ 39 := by
    intro eq
    have rest (l : Axis) (hl:h≠l) (il:i≠l) (jl:j≠l) (kl:k≠l) :=
      Facet80.gap prev f38 f39 g ok h i j k l ne hk ik jk hl il jl kl s A heavy p q eq
    exact Joint73.physical g ok h i ne.1 s A heavy
      (last g h i j k s ne.2.1 ne.2.2 hk ik jk
       (Columns73.actual g ok h i ne.1 s A heavy).1 p q eq rest)
  omega
#print axioms separate
end Q481
