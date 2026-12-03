import Light71

namespace Prism73
open Full62 QuarterCuts69 Boundary69 Light71

private theorem prices : ∀ i : Fin 14,
  cap i.val+cap (13-i.val)≤211 ∧
  (211≤cap i.val+cap (13-i.val) → i.val=6 ∨ i.val=7) := by
  decide +kernel

private theorem costs (g : Graph) (h i j : Axis) (ne : h ≠ i ∧ h ≠ j ∧ i ≠ j)
    (s t : Bool) (hs : joins g i h s=51) :
    holes g h i j s t + holes g h i j s (!t)=13 := by
  have q:=sideTotal g h i ne.1 s
  have r:=(row g h i j s t).trans (marginalEq g h i s)
  omega

private theorem pairBound (facts : Quarter69.UpperInputs) (g : Graph) (sq : free g)
    (h i j : Axis) (ne : h ≠ i ∧ h ≠ j ∧ i ≠ j) (s t : Bool) (hs : joins g i h s=51) :
    interior g h i s ≤ 211 + joins g i j s ∧
      (interior g h i s=211+joins g i j s → holes g h i j s t=6 ∨ holes g h i j s t=7) := by
  have k:=costs g h i j ne s t hs
  have p:=prices ⟨holes g h i j s t,by omega⟩
  have a:=Lift69.bound facts g sq h i j ne s t
  have b:=Lift69.bound facts g sq h i j ne s (!t)
  have e:=interior_eq_shore g h i j s t ne
  unfold Boundary69.shore at e
  dsimp only at p
  have comp : 13-holes g h i j s t = holes g h i j s (!t) := by omega
  rw [comp] at p
  exact ⟨by omega,fun eq => p.2 (by omega)⟩

theorem upper211 (facts : Quarter69.UpperInputs) (g : Graph) (sq : free g)
    (h i j : Axis) (ne : h ≠ i ∧ h ≠ j ∧ i ≠ j) (s : Bool) (hs : joins g i h s=51) :
    interior g h i s ≤ 211 + joins g i j s :=
  (pairBound facts g sq h i j ne s false hs).1

def size (g : Quarter69.Graph) := Quarter69.horizontal g + Quarter69.vertical g

def split (g : Graph) (h i j : Axis) (s t : Bool) :=
  holes g h i j s t=6 ∧ holes g h i j s (!t)=7 ∧
    horizontal g h i j s t=104 ∧ horizontal g h i j s (!t)=107 ∧
    size (Lift69.restrict g h i j s t)=130 ∧ size (Lift69.restrict g h i j s (!t))=132

private theorem oriented (facts : Quarter69.UpperInputs) (g : Graph) (sq : free g)
    (h i j : Axis) (ne : h ≠ i ∧ h ≠ j ∧ i ≠ j) (s t : Bool) (hs : joins g i h s=51)
    (eq : interior g h i s = 211 + joins g i j s) (k : holes g h i j s t=6) :
    split g h i j s t := by
  have c:=costs g h i j ne s t hs
  have l : holes g h i j s (!t)=7 := by omega
  have a:=Lift69.bound facts g sq h i j ne s t
  have b:=Lift69.bound facts g sq h i j ne s (!t)
  rw [k,show cap 6=104 from rfl] at a
  rw [l,show cap 7=107 from rfl] at b
  have e:=interior_eq_shore g h i j s t ne
  unfold Boundary69.shore at e
  have v:=Quarter69.verticalPartition (Lift69.restrict g h i j s t)
  have u:=Quarter69.verticalPartition (Lift69.restrict g h i j s (!t))
  rw [Lift69.holes g h i j ne s t,k] at v
  rw [Lift69.holes g h i j ne s (!t),l] at u
  unfold split size
  rw [Lift69.horizontal g h i j ne s t,Lift69.horizontal g h i j ne s (!t)]
  omega

theorem equality (facts : Quarter69.UpperInputs) (g : Graph) (sq : free g)
    (h i j : Axis) (ne : h ≠ i ∧ h ≠ j ∧ i ≠ j) (s : Bool) (hs : joins g i h s=51)
    (eq : interior g h i s = 211 + joins g i j s) :
    ∃ t : Bool, split g h i j s t := by
  rcases (pairBound facts g sq h i j ne s false hs).2 eq with a | b
  · exact ⟨false,oriented facts g sq h i j ne s false hs eq a⟩
  · have w:=costs g h i j ne s false hs
    change holes g h i j s false+holes g h i j s true=13 at w
    exact ⟨true,oriented facts g sq h i j ne s true hs eq (by omega)⟩
#print axioms upper211
#print axioms equality
end Prism73
