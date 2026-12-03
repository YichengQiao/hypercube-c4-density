import Three74
namespace Two74
open Full62 QuarterCuts69 Light71 Boundary69 Three74
set_option maxHeartbeats 1100000

structure Inputs : Prop where
  prev : Three74.Previous
  upper1 : pair 247 103 107
  upper2 : pair 247 104 106
  low : pair 246 103 106

theorem two (u : Inputs) (g : Graph) (sq : free g) (h i j : Axis)
    (ne : h≠i ∧ h≠j ∧ i≠j) (s : Bool)
    (prof : Paper70.ProfileA g h) (hs : joins g i h s=51) (tiny : joins g i j s≤37) :
    joins g i j s=37 ∧ interior g h i s=246 ∧ saturated g h i j s ∧
    ∃ t : Bool, holes g h i j s t=6 ∧ holes g h i j s (!t)=7 ∧
      ((horizontal g h i j s t=102 ∧ horizontal g h i j s (!t)=107) ∨
       (horizontal g h i j s t=104 ∧ horizontal g h i j s (!t)=105)) :=by
  obtain ⟨q,p,sat,t,x,y,e⟩:=three u.prev u.upper1 u.upper2 g sq h i j ne s prof hs tiny
  refine ⟨q,p,sat,t,x,y,?_⟩
  simp [Three74.options] at e
  rcases e with a|a|a
  · exact .inl a
  · have m : Columns73.lowest g h i s 37 :=
      ⟨fun k h' i'=>Columns73.lower37 u.prev.cube u.prev.ext g sq h i k ⟨ne.1,h',i'⟩ s prof hs,
       j,ne.2.1,ne.2.2,q⟩
    have d:=(Columns73.actual g sq h i ne.1 s prof hs).1
    have bad:=Joint73.physical g sq h i ne.1 s prof hs
    exact (bad (u.low _ _ _ _ _ _ ne.2.1 ne.2.2 d p m q x y a.1 a.2 sat)).elim
  · exact .inr a

theorem finalBound (u : Inputs) (one : pair 246 102 107) (last : pair 246 104 105)
    (g : Graph) (sq : free g) (h i j : Axis) (ne : h≠i ∧ h≠j ∧ i≠j)
    (s : Bool) (prof : Paper70.ProfileA g h) (hs : joins g i h s=51) : 38 ≤ joins g i j s :=by
  by_cases tiny:joins g i j s≤37
  · obtain ⟨q,p,sat,t,x,y,e⟩:=two u g sq h i j ne s prof hs tiny
    have m : Columns73.lowest g h i s 37 :=
      ⟨fun k h' i'=>Columns73.lower37 u.prev.cube u.prev.ext g sq h i k ⟨ne.1,h',i'⟩ s prof hs,
       j,ne.2.1,ne.2.2,q⟩
    have d:=(Columns73.actual g sq h i ne.1 s prof hs).1
    have bad:=Joint73.physical g sq h i ne.1 s prof hs
    rcases e with a|a
    · exact (bad (one _ _ _ _ _ _ ne.2.1 ne.2.2 d p m q x y a.1 a.2 sat)).elim
    · exact (bad (last _ _ _ _ _ _ ne.2.1 ne.2.2 d p m q x y a.1 a.2 sat)).elim
  · omega
#print axioms two
#print axioms finalBound
end Two74
