import Paper72
namespace NoTwelve72
open Frame72 Full62 Light71

/-- Residual native input. Only the six ordinary columns and the chosen
    52 designated edges on one side are specified. -/
def Residual :=
  ∀ g h i s, horizontalData g h i s → interior g h i s=246 →
    ¬Paper72.augmentable g h i s → Paper72.packing (board g h i s) 85

theorem noTwelve (cube : Quarter69.UpperInputs) (wide : WideUpper)
    (high : Paper72.Coverage) (low : Residual)
    (g : Graph) (sq : free g) (h i : Axis) (hi : h≠i) (s : Bool)
    (prof : Paper70.ProfileA g h) : Relabel67.holeCount g h i s≠12 := by
  intro h12
  obtain ⟨size,_,alone⟩:=Paper72.rigid cube wide high g sq h i hi s prof h12
  obtain ⟨data,ok⟩:=actual g sq h i hi s prof h12
  have bad:=Paper72.pack _ _ (low g h i s data size alone)
  exact Joint72.impossible bad _ _ _ ok

def Narrow :=
  ∀ (g : Graph), free g → ∀ h i, h≠i → ∀ s,
    53 ≤ Boundary69.joins g i h s → interior g h i s ≤ 245

/-- Apply separately to either choice of sign. -/
theorem limits (cube : Quarter69.UpperInputs) (wide : WideUpper) (narrow : Narrow)
    (high : Paper72.Coverage) (low : Residual)
    (g : Graph) (sq : free g) (h i : Axis) (hi : h≠i) (s : Bool)
    (prof : Paper70.ProfileA g h) :
    13 ≤ Relabel67.holeCount g h i s ∧ Relabel67.holeCount g h i s ≤ 27 ∧
      37 ≤ Boundary69.joins g i h s ∧ Boundary69.joins g i h s ≤ 51 := by
  have existsThird : ∃ j : Axis, h≠j ∧ i≠j := by
    by_cases a : h≠0 ∧ i≠0
    · exact ⟨0,a⟩
    by_cases b : h≠1 ∧ i≠1
    · exact ⟨1,b⟩
    have pt : ∀ (x y : Fin 8), ¬ (x≠0 ∧ y≠0) → ¬ (x≠1 ∧ y≠1) →
        x≠2 ∧ y≠2 := by decide +kernel
    exact ⟨2,pt h i a b⟩
  obtain ⟨j,hj,ij⟩ := existsThird
  have bound (t : Bool) : 13 ≤ Relabel67.holeCount g h i t := by
    have ceil:=narrow g sq h i hi t
    have no:=noTwelve cube wide high low g sq h i hi t prof
    have floor:=ShoreLower69.floor cube g sq h i j t false ⟨hi,hj,ij⟩ prof.2
    rw [←interior_eq_shore g h i j t false ⟨hi,hj,ij⟩] at floor
    have eq:=sideTotal g h i hi t
    by_cases e:53 ≤ Boundary69.joins g i h t
    · have :=ceil e
      omega
    · omega
  have a:=bound s
  have b:=bound (!s)
  have n:=sumHoles g h i hi s
  have h88:=prof.1
  have align:=sideTotal g h i hi s
  omega

#print axioms noTwelve
#print axioms limits
end NoTwelve72
