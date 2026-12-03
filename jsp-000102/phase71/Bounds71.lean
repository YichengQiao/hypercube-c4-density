import Paper70
namespace Bounds71
open Full62 QuarterCuts69
private theorem ceiling (k : Nat) : cap k ≤ 112 := by
  by_cases small : k < 12
  · have ck (x : Fin 12) : cap x.val ≤ 112 := by decide +revert +kernel
    exact ck ⟨k,small⟩
  · unfold cap
    rw [List.getElem?_eq_none (show ([80,85,90,95,100,101,104,107,108,109,110,111] : List Nat).length≤k from Nat.le_of_not_lt small)]
    decide
private theorem test (k : Fin 13)
    (big : 425 ≤ cap k.val + cap (12-k.val) + cap (13-k.val) + 112) :
    k.val = 3 ∨ k.val = 4 ∨ k.val = 5 ∨ k.val = 6 := by decide +revert +kernel

def Adjacent (g : Graph) (h i j : Axis) (s t : Bool) :=
  free g ∧ Paper70.ProfileA g h ∧ (h≠i ∧ h≠j ∧ i≠j) ∧
    Relabel67.holeCount g h i s=12 ∧ Relabel67.holeCount g h j t=13

theorem overlap (facts : Quarter69.UpperInputs) (g : Graph) (h i j : Axis)
    (s t : Bool) (a : Adjacent g h i j s t) :
    holes g h i j s t=3 ∨ holes g h i j s t=4 ∨
    holes g h i j s t=5 ∨ holes g h i j s t=6 := by
  obtain ⟨sq,prof,ne,p,q⟩ := a
  have light (d : Axis) (m : d∈others h i j) : Physical66.direction g d=85 := by
    have c : (d≠h ∧ d≠i) ∧ d≠j := by simpa [others] using (List.mem_filter.mp m).2
    exact prof.2 d c.1.1
  have count := total g h i j s t ne light
  have left := (row g h i j s t).trans ((marginalEq g h i s).trans p)
  have right := (col g h i j s t).trans ((marginalEq g h j t).trans q)
  have first := Lift69.bound facts g sq h i j ne s t
  have second := Lift69.bound facts g sq h i j ne s (!t)
  have third := Lift69.bound facts g sq h i j ne (!s) t
  have last := Nat.le_trans (Lift69.bound facts g sq h i j ne (!s) (!t)) (ceiling _)
  have b : holes g h i j s (!t)=12-holes g h i j s t := by omega
  have c : holes g h i j (!s) t=13-holes g h i j s t := by omega
  rw [b] at second
  rw [c] at third
  exact test ⟨holes g h i j s t,by omega⟩ (by dsimp only; omega)
#print axioms overlap
end Bounds71
