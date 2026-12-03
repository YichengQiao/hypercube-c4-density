import Joint73
import Cases73
import Mixed73
namespace Terminal73
open Frame72 Full62 Light71 Boundary69 QuarterCuts69
set_option maxHeartbeats 1200000

/-- A predicate on partial faces, without assigned crossing edges.
    This field requires both the balanced and the two unbalanced placements. -/
def top :=
  ∀ g h i s, Columns73.data g h i s → interior g h i s=248 →
    Columns73.lowest g h i s 37 → Joint73.Refutation (board g h i s) 85 [] [] []

theorem top38 (cube : Quarter69.UpperInputs) (ext : top)
    (g : Graph) (sq : free g) (h i j : Axis) (ne : h≠i ∧ h≠j ∧ i≠j)
    (s : Bool) (prof : Paper70.ProfileA g h) (hs : joins g i h s=51)
    (p : interior g h i s=248) : 38≤joins g i j s := by
  have lower (l : Axis) (a : h≠l) (b : i≠l) : 37≤joins g i l s:=by
    have :=Prism73.upper211 cube g sq h i l ⟨ne.1,a,b⟩ s hs
    omega
  have hj:=lower j ne.2.1 ne.2.2
  by_cases e:joins g i j s=37
  · have d:=(Columns73.actual g sq h i ne.1 s prof hs).1
    have bad:=ext g h i s d p ⟨lower,j,ne.2.1,ne.2.2,e⟩
    exact (Joint73.physical g sq h i ne.1 s prof hs bad).elim
  · omega

def options : List (Nat × Nat × Nat × Nat) :=
 [(246,5,101,108),(246,6,102,107),(246,6,103,106),(246,6,104,105),
  (247,6,103,107),(247,6,104,106)]

theorem six (cube : Quarter69.UpperInputs) (ext : Columns73.Inputs)
    (small : Small73.packingInput) (mixed : Mixed73.packingInput) (last : top)
    (g : Graph) (sq : free g) (h i j : Axis) (ne : h≠i ∧ h≠j ∧ i≠j)
    (s : Bool) (prof : Paper70.ProfileA g h) (hs : joins g i h s=51)
    (hj : joins g i j s≤37) :
    joins g i j s=37 ∧ ∃ t : Bool, (interior g h i s, holes g h i j s t,
       horizontal g h i j s t,horizontal g h i j s (!t)) ∈ options ∧
       (holes g h i j s t=5 → Mixed73.good g h i j s t) := by
  obtain ⟨v,t,e⟩:=Cases73.seven cube ext small g sq h i j ne s prof hs hj
  refine ⟨v,t,?_,fun five=>(Mixed73.oddIf37 cube mixed g sq h i j ne s t prof hs five hj).2.2.2⟩
  have np : interior g h i s≠248:=fun p=>by
    have :=top38 cube last g sq h i j ne s prof hs p
    omega
  have eq : Cases73.options=options++[(248,6,104,107)]:=rfl
  rw [eq,List.mem_append,List.mem_singleton] at e
  rcases e with yes|no
  · exact yes
  · exact (np (congrArg Prod.fst no)).elim

#print axioms top38
#print axioms six
end Terminal73
