import Shift74
namespace Three74
open Full62 QuarterCuts69 Light71 Boundary69
set_option maxHeartbeats 1600000

def endpoint (p : Nat) :=
  ∀ (g : Graph), free g → ∀ h i j, h≠i ∧ h≠j ∧ i≠j →
    ∀ s, Paper70.ProfileA g h → joins g i h s=51 →
      interior g h i s=p → 38≤joins g i j s

def saturated (g : Graph) (h i j : Axis) (s : Bool) :=
  ∀ d : Axis, d≠h → d≠i → d≠j → ∀ x : Nat, ¬Move74.qualifies g i d s x

theorem descend (p : Nat) (up : endpoint (p+1))
    (g : Graph) (sq : free g) (h i j : Axis) (ne : h≠i ∧ h≠j ∧ i≠j) (s : Bool)
    (a : Paper70.ProfileA g h) (hs : joins g i h s=51)
    (side : interior g h i s=p) (tiny : joins g i j s≤37) :
    saturated g h i j s := by
  intro d dh di dj x good
  have n:=a.2 d dh
  obtain ⟨b,ok,size,plus,other⟩:=Shift74.transfer g sq i d (Ne.symm di) s x good (by omega)
  have prof : Paper70.ProfileA b h := ⟨(size h).trans a.1,fun k m=>(size k).trans (a.2 k m)⟩
  have nd : axes.Nodup:=by decide +kernel
  have inA : ∀ k : Axis,k∈axes:=by decide +kernel
  have mem : d∈away h i:=by simp [away,inA,dh,di]
  have extra : interior b h i s=interior g h i s+1:=
    Shift74.increment (away h i) (nd.filter _) d mem _ _ plus (fun k _ l=>other k l)
  have bg:=up b ok h i j ne s prof ((other h (Ne.symm dh)).trans hs) (by omega)
  have eq:=other j (Ne.symm dj)
  omega

structure Previous : Prop where
  cube : Quarter69.UpperInputs
  ext : Columns73.Inputs
  small : Small73.packingInput
  mixed : Mixed73.packingInput
  odd : Odd58.packingInput
  high : Terminal73.top

def pair (p u v : Nat) :=
  ∀ g h i j s t, h≠j → i≠j → Columns73.data g h i s →
    interior g h i s=p → Columns73.lowest g h i s 37 → joins g i j s=37 →
    holes g h i j s t=6 → holes g h i j s (!t)=7 →
    horizontal g h i j s t=u → horizontal g h i j s (!t)=v →
    saturated g h i j s → Joint73.Refutation (Frame72.board g h i s) 85 [] [] []

theorem middle (prev : Previous) (a : pair 247 103 107) (b : pair 247 104 106) :
    endpoint 247 := by
  intro g sq h i j ne s prof hs hp
  by_cases e:joins g i j s≤37
  · have high : endpoint 248:=Terminal73.top38 prev.cube prev.high
    have sat:=descend 247 high g sq h i j ne s prof hs hp e
    obtain ⟨q,t,l,r,x⟩:=Final73.five prev.cube prev.ext prev.small prev.mixed prev.odd prev.high
      g sq h i j ne s prof hs e
    have m : Columns73.lowest g h i s 37 :=
      ⟨fun k h' i'=>Columns73.lower37 prev.cube prev.ext g sq h i k ⟨ne.1,h',i'⟩ s prof hs,
       j,ne.2.1,ne.2.2,q⟩
    have d:=(Columns73.actual g sq h i ne.1 s prof hs).1
    have bad:=Joint73.physical g sq h i ne.1 s prof hs
    simp [Final73.options,hp] at x
    rcases x with v|v
    · exact (bad (a _ _ _ _ _ _ ne.2.1 ne.2.2 d hp m q l r v.1 v.2 sat)).elim
    · exact (bad (b _ _ _ _ _ _ ne.2.1 ne.2.2 d hp m q l r v.1 v.2 sat)).elim
  · omega

def options : List (Nat × Nat) := [(102,107),(103,106),(104,105)]

theorem three (prev : Previous) (a : pair 247 103 107) (b : pair 247 104 106)
    (g : Graph) (sq : free g) (h i j : Axis) (ne : h≠i ∧ h≠j ∧ i≠j) (s : Bool)
    (prof : Paper70.ProfileA g h) (hs : joins g i h s=51) (tiny : joins g i j s≤37) :
    joins g i j s=37 ∧ interior g h i s=246 ∧ saturated g h i j s ∧
    ∃ t : Bool, holes g h i j s t=6 ∧ holes g h i j s (!t)=7 ∧
      (horizontal g h i j s t,horizontal g h i j s (!t)) ∈ options := by
  have endp:=middle prev a b
  obtain ⟨q,t,k,w,v⟩:=Final73.five prev.cube prev.ext prev.small prev.mixed prev.odd prev.high
    g sq h i j ne s prof hs tiny
  have no : interior g h i s≠247 :=fun bad=>by
    have :=endp g sq h i j ne s prof hs bad
    omega
  have hp : interior g h i s=246 :=by
    simp [Final73.options,no] at v
    rcases v with r|r|r <;> exact r.1
  refine ⟨q,hp,descend 246 endp g sq h i j ne s prof hs hp tiny,t,k,w,?_⟩
  simpa [Final73.options,options,hp] using v

#print axioms descend
#print axioms middle
#print axioms three
end Three74
