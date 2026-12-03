import Two74
import General74

namespace Profile74
open Full62 Boundary69 Physical66

/-- External finite premises are propositions, not custom axioms. -/
structure Finite : Prop where
  prev : Two74.Inputs
  one : Three74.pair 246 102 107
  last : Three74.pair 246 104 105

def localBound (b : Graph) (h : Axis) :=
  ∀ i j, h≠i → h≠j → i≠j → ∀ s, joins b i h s=51 → 38≤joins b i j s

theorem excludes37 (u : Finite) (g : Graph) (ok : free g) (h : Axis)
    (a : Paper70.ProfileA g h) : localBound g h :=
  fun i j hi hj ij s hs => Two74.finalBound u.prev u.one u.last g ok h i j ⟨hi,hj,ij⟩ s a hs

/-- The facet implication is applied *after* the parity normalization. -/
theorem existsIff (u : Finite) (h : Axis) (pat : Axis→Bool) :
    (∃ g, free g ∧ Paper70.ProfileA g h) ↔
      ∃ b, free b ∧ Paper70.ProfileA b h ∧ Block74.doubled b pat ∧ localBound b h := by
  constructor
  · rintro ⟨g,ok,A⟩
    have high (d : Axis) : 65≤direction g d:=by
      by_cases e:d=h
      · subst d
        rw [A.1]
        decide
      · rw [A.2 d e]
        decide
    obtain ⟨b,sq,v,x⟩:=Block74.canonical g ok high pat
    have B : Paper70.ProfileA b h:=⟨(v h).trans A.1,fun k hk => (v k).trans (A.2 k hk)⟩
    exact ⟨b,sq,B,x,excludes37 u b sq h B⟩
  · rintro ⟨b,ok,B,_,_⟩
    exact ⟨b,ok,B⟩
#print axioms excludes37
#print axioms existsIff
end Profile74
