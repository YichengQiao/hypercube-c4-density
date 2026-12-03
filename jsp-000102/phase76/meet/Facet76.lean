import Facet75
import Profile74

namespace Facet76
open Frame72 Full62 Light71 Boundary69 QuarterCuts69
set_option maxHeartbeats 1400000
set_option maxRecDepth 4000

/-- External finite coverage of one ordered split. No vertical placements on
    the far facet and no joins across the main cut need to be specified. -/
def checked (k u v : Nat) :=
  ∀ g h i j s t, h≠j → i≠j → Columns73.data g h i s →
    interior g h i s=247 → Columns73.lowest g h i s 38 → joins g i j s=38 →
    holes g h i j s t=k → holes g h i j s (!t)=13-k →
    horizontal g h i j s t=u → horizontal g h i j s (!t)=v →
    Joint73.Refutation (board g h i s) 85 [] [] []

def options : List (Nat × Nat) := [(102,107),(103,106),(104,105)]

private theorem prices : ∀ k : Fin 7,
    209≤cap k.val+cap (13-k.val) → k.val=4 ∨ k.val=5 ∨ k.val=6 := by
  decide +kernel

/-- The split conclusion needs only the older minimum-column bound and
    the two new native exclusions. -/
theorem split (prev : Profile74.Finite)
    (four : checked 4 100 109) (five : checked 5 101 108)
    (g : Graph) (ok : free g) (h i j : Axis) (ne:h≠i ∧ h≠j ∧ i≠j)
    (s : Bool) (A : Paper70.ProfileA g h) (heavy : joins g i h s=51)
    (p : interior g h i s=247) (q : joins g i j s=38) :
    ∃ t : Bool, holes g h i j s t=6 ∧ holes g h i j s (!t)=7 ∧
      (horizontal g h i j s t, horizontal g h i j s (!t)) ∈ options := by
  have low : Columns73.lowest g h i s 38 :=
    ⟨fun d hd id => Profile74.excludes37 prev g ok h A i d ne.1 hd id s heavy,
      j,ne.2.1,ne.2.2,q⟩
  obtain ⟨data,_⟩:=Columns73.actual g ok h i ne.1 s A heavy
  have count (t : Bool) : holes g h i j s t+holes g h i j s (!t)=13 := by
    have a:=sideTotal g h i ne.1 s
    have b:=(row g h i j s t).trans (marginalEq g h i s)
    omega
  have small : ∃ t, holes g h i j s t ≤ 6 := by
    by_cases b:holes g h i j s false≤6
    · exact ⟨false,b⟩
    have x:=count false
    change holes g h i j s false+holes g h i j s true=13 at x
    exact ⟨true, by omega⟩
  obtain ⟨t,le⟩:=small
  have c:=count t
  have comp : 13-holes g h i j s t=holes g h i j s (!t) := by omega
  have a:=Lift69.bound prev.prev.prev.cube g ok h i j ne s t
  have b:=Lift69.bound prev.prev.prev.cube g ok h i j ne s (!t)
  have e:=interior_eq_shore g h i j s t ne
  unfold Boundary69.shore at e
  have price:=prices ⟨holes g h i j s t,by omega⟩
  dsimp only at price
  rw [comp] at price
  rcases price (by omega) with u | u | u
  · have v : holes g h i j s (!t)=9 := by omega
    rw [u,show cap 4=100 from rfl] at a
    rw [v,show cap 9=109 from rfl] at b
    have f:=four g h i j s t ne.2.1 ne.2.2 data p low q u v (by omega) (by omega)
    exact (Joint73.physical g ok h i ne.1 s A heavy f).elim
  · have v : holes g h i j s (!t)=8 := by omega
    rw [u,show cap 5=101 from rfl] at a
    rw [v,show cap 8=108 from rfl] at b
    have f:=five g h i j s t ne.2.1 ne.2.2 data p low q u v (by omega) (by omega)
    exact (Joint73.physical g ok h i ne.1 s A heavy f).elim
  · have v : holes g h i j s (!t)=7 := by omega
    rw [u,show cap 6=104 from rfl] at a
    rw [v,show cap 7=107 from rfl] at b
    refine ⟨t,u,v,?_⟩
    simp only [options,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq]
    omega

/-- In each of the five other directions, adding a single missing edge in
    the near facet would already make a square inside that facet. -/
theorem saturated (cube : Quarter69.UpperInputs) (old : Terminal73.top) (up : Facet75.top)
    (g : Graph) (ok : free g) (h i j : Axis) (ne:h≠i ∧ h≠j ∧ i≠j)
    (s : Bool) (A : Paper70.ProfileA g h) (heavy : joins g i h s=51)
    (p : interior g h i s=247) (q : joins g i j s=38) :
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
  have bg:=Facet75.top39 cube old up b freeB h i j ne s prof
    ((other h (Ne.symm dh)).trans heavy) (by omega)
  have eq:=other j (Ne.symm dj)
  omega

theorem three (prev : Profile74.Finite) (up : Facet75.top)
    (four : checked 4 100 109) (five : checked 5 101 108)
    (g : Graph) (ok : free g) (h i j : Axis) (ne:h≠i ∧ h≠j ∧ i≠j)
    (s : Bool) (A : Paper70.ProfileA g h) (heavy : joins g i h s=51)
    (p : interior g h i s=247) (q : joins g i j s=38) :
    Three74.saturated g h i j s ∧
      ∃ t : Bool, holes g h i j s t=6 ∧ holes g h i j s (!t)=7 ∧
        (horizontal g h i j s t, horizontal g h i j s (!t)) ∈ options :=
  ⟨saturated prev.prev.prev.cube prev.prev.prev.high up g ok h i j ne s A heavy p q,
   split prev four five g ok h i j ne s A heavy p q⟩

#print axioms split
#print axioms saturated
#print axioms three
end Facet76
