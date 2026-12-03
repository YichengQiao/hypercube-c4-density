import Facet78
namespace Facet79
open Light71 Boundary69 QuarterCuts69 Full62
set_option maxHeartbeats 1000000

/-- Explicit external input for the nine remaining quota patterns. -/
def checked :=
  ∀ g h i j s t, h≠j → i≠j → Columns73.data g h i s →
    interior g h i s=247 → joins g i j s=38 →
    holes g h i j s t=6 → holes g h i j s (!t)=7 →
    (horizontal g h i j s t,horizontal g h i j s (!t))∈Facet76.options →
    (∀ d∈others h i j,40≤joins g i d s) →
    (∀ d∈others h i j, ∀ e∈others h i j, d≠e →
      joins g i d s≤43 ∨ joins g i e s≤43) →
    3≤Facet78.oddCount g h i j s →
    Joint73.Refutation (Frame72.board g h i s) 85 [] [] []

theorem middle39 (prev : Profile74.Finite)
    (four:Facet76.checked 4 100 109) (five:Facet76.checked 5 101 108)
    (cap:Facet77.chamberInput) (older:Facet77.checked)
    (old9:Facet78.checked) (new9:checked)
    (g:Graph) (ok:free g) (h i j:Axis) (ne:h≠i ∧ h≠j ∧ i≠j)
    (s:Bool) (A:Paper70.ProfileA g h) (heavy:joins g i h s=51)
    (p:interior g h i s=247) : 39≤joins g i j s := by
  have lb := Profile74.excludes37 prev g ok h A i j ne.1 ne.2.1 ne.2.2 s heavy
  apply Classical.byContradiction
  intro b
  have q : joins g i j s = 38 := by omega
  have odd := Facet78.threeOdd prev four five cap older old9 g ok h i j ne s A heavy p q
  obtain ⟨t,k,l,opts⟩:=Facet76.split prev four five g ok h i j ne s A heavy p q
  obtain ⟨lo,up⟩:=Facet77.frontier prev four five cap older g ok h i j ne s A heavy p q
  have info:=(Columns73.actual g ok h i ne.1 s A heavy).1
  exact Joint73.physical g ok h i ne.1 s A heavy
    (new9 g h i j s t ne.2.1 ne.2.2 info p q k l opts lo up odd)
#print axioms middle39
theorem saturated (prev : Profile74.Finite)
    (four:Facet76.checked 4 100 109) (five:Facet76.checked 5 101 108)
    (cap:Facet77.chamberInput) (older:Facet77.checked)
    (old9:Facet78.checked) (new9:checked)
    (g:Graph) (ok:free g) (h i j:Axis) (ne:h≠i ∧ h≠j ∧ i≠j)
    (s:Bool) (A:Paper70.ProfileA g h) (heavy:joins g i h s=51)
    (p:interior g h i s=246) (q:joins g i j s=38) :
    Three74.saturated g h i j s := by
  intro d dh di dj x qual
  have quota:=A.2 d dh
  obtain ⟨b,freeB,size,plus,other⟩:=Shift74.transfer g ok i d (Ne.symm di) s x qual (by omega)
  have prof : Paper70.ProfileA b h :=
    ⟨(size h).trans A.1,fun k m=>(size k).trans (A.2 k m)⟩
  have nd : axes.Nodup:=by decide +kernel
  have inA : ∀ k : Axis,k∈axes:=by decide +kernel
  have mem : d∈away h i:=by simp [away,inA,dh,di]
  have extra : interior b h i s=interior g h i s+1:=
    Shift74.increment (away h i) (nd.filter _) d mem _ _ plus (fun k _ l=>other k l)
  have bg:=middle39 prev four five cap older old9 new9 b freeB h i j ne s prof
    ((other h (Ne.symm dh)).trans heavy) (by omega)
  have eq:=other j (Ne.symm dj)
  omega
#print axioms saturated
end Facet79
