import Lift69
namespace Boundary69
open Full62 QuarterCuts69
open Transfer63 (tot)

/-- Physical joining edges in direction j on the chosen i-side, over both heavy layers. -/
def joins (g : Graph) (i j : Axis) (s : Bool) :=
  tot (half (lows j) i s) (fun x=>(on g x j).toNat)
def shore (g : Graph) (h i j : Axis) (s t : Bool) :=
  horizontal g h i j s t + horizontal g h i j s (!t) + joins g i j s

/-- Conditional on the certified 3/9 interface bound and the preceding 246
    near-shore minimum, overlapping twelve-hole sides have four or five common holes. -/
theorem fourOrFive (facts : Quarter69.UpperInputs) (g : Graph) (sq : Full62.free g)
    (h i j : Axis) (s t : Bool) (ne : h≠i ∧ h≠j ∧ i≠j)
    (light : ∀d∈others h i j,Physical66.direction g d=85)
    (first : marginal g h i s=12) (second : marginal g h j t=12)
    (lower : 246 ≤ shore g h i j s t)
    (interface : holes g h i j s t=3 → holes g h i j s (!t)=9 →
       horizontal g h i j s t=95 → horizontal g h i j s (!t)=109 → joins g i j s≤40) :
    holes g h i j s t=4 ∨ holes g h i j s t=5 := by
  rcases Lift69.twoTwelves facts g sq h i j s t ne light first second with k|k|k
  · have r:=(row g h i j s t).trans first
    have c:=(col g h i j s t).trans second
    have t1 : holes g h i j s (!t)=9 := by omega
    have s1 : holes g h i j (!s) t=9 := by omega
    have a:=Lift69.bound facts g sq h i j ne s t
    have b:=Lift69.bound facts g sq h i j ne s (!t)
    have d:=Lift69.bound facts g sq h i j ne (!s) t
    rw [k] at a;rw [t1] at b;rw [s1] at d
    rw [show cap 3=95 from rfl] at a
    rw [show cap 9=109 from rfl] at b d
    let other:=Lift69.restrict g h i j (!s) (!t)
    have ofree:=Lift69.free g sq h i j ne (!s) (!t)
    have l:=facts.layer56 other ofree false
    have u:=facts.layer56 other ofree true
    have o:=Lift69.horizontal g h i j ne (!s) (!t)
    change Quarter69.layer other false+Quarter69.layer other true=_ at o
    have z:=total g h i j s t ne light
    have q:=interface k t1 (by omega) (by omega)
    unfold shore at lower;omega
  · exact Or.inl k
  · exact Or.inr k
#print axioms fourOrFive
end Boundary69
