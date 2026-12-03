import Prism73
import Packing73
namespace Columns73
open Frame72 Full62 Light71 Boundary69
set_option maxHeartbeats 1200000

def data (g : Graph) (h i : Axis) (s : Bool) :=
  h≠i ∧ partialFree g h i s ∧ joins g i h s=51 ∧
    (∀ d, d≠h → d≠i → Physical66.direction g d=85)

theorem actual (g : Graph) (sq : free g) (h i : Axis) (hi : h≠i) (s : Bool)
    (prof : Paper70.ProfileA g h) (hs : joins g i h s=51) :
    data g h i s ∧ ∀ k, ¬Packing73.Reduction (board g h i s) 85 k := by
  have a:=sideTotal g h i hi s
  have b:=sideTotal g h i hi (!s)
  have c:=sumHoles g h i hi s
  have e:=prof.1
  have count : joins g i h (!s)=37:=by omega
  let X:=bit g i (move h false)
  let Y:=bit g i (move h true)
  let Z:=bit g h (move i (!s))
  have far : Charge72.weight (board g h i s).sites Z=37 :=
    (side g h i hi (!s)).trans count
  have legal : Joint72.legal (board g h i s) 85 X Y Z := by
    refine ⟨square g sq h i hi s,independent g sq i h _,independent g sq i h _,
      independent g sq h i _,?_,by omega⟩
    simp only [board,X,Y,across g h i hi,prof.2 i (Ne.symm hi),Nat.le_refl]
  refine ⟨⟨hi,fun x u f d ne _ _ _=>sq x u f d ne,hs,fun d dh _ => prof.2 d dh⟩,?_⟩
  intro k ref
  exact Packing73.undo ref (List.nodup_range.filter _ |>.filter _) X Y Z legal (by omega)

def lowest (g : Graph) (h i : Axis) (s : Bool) (n : Nat) :=
  (∀ j, h≠j → i≠j → n ≤ joins g i j s) ∧
  (∃ j, h≠j ∧ i≠j ∧ joins g i j s=n)

/-- Native enumeration inputs. No assumption that the unknown far designated
    edges or the edges across the cut have been placed. -/
def check (p m k : Nat) :=
  ∀ g h i s, data g h i s → interior g h i s=p →
    lowest g h i s m → Packing73.Reduction (board g h i s) 85 k

structure Inputs : Prop where
  a : check 246 35 0
  b : check 246 36 0
  c : check 247 36 1

theorem lower37 (cube : Quarter69.UpperInputs) (ext : Inputs)
    (g : Graph) (sq : free g) (h i j : Axis) (ne : h≠i ∧ h≠j ∧ i≠j)
    (s : Bool) (prof : Paper70.ProfileA g h) (hs : joins g i h s=51) :
    37 ≤ joins g i j s := by
  have floor:=ShoreLower69.floor cube g sq h i j s false ne prof.2
  rw [←interior_eq_shore g h i j s false ne] at floor
  obtain ⟨d,no⟩:=actual g sq h i ne.1 s prof hs
  have price (l : Axis) (hl : h≠l) (il : i≠l) :=
    Prism73.upper211 cube g sq h i l ⟨ne.1,hl,il⟩ s hs
  have one (l : Axis) (hl : h≠l) (il : i≠l) : 35 ≤ joins g i l s := by
    have :=price l hl il
    omega
  have two (l : Axis) (hl : h≠l) (il : i≠l) : 36 ≤ joins g i l s := by
    have base:=one l hl il
    have :=price l hl il
    by_cases bad : joins g i l s=35
    · exact (no 0 (ext.a _ _ _ _ d (by omega) ⟨one,l,hl,il,bad⟩)).elim
    · omega
  have base:=two j ne.2.1 ne.2.2
  have :=price j ne.2.1 ne.2.2
  by_cases bad : joins g i j s=36
  · have lo : lowest g h i s 36:=⟨two,j,ne.2.1,ne.2.2,bad⟩
    rcases (show interior g h i s=246 ∨ interior g h i s=247 by omega) with a|b
    · exact (no 0 (ext.b _ _ _ _ d a lo)).elim
    · exact (no 1 (ext.c _ _ _ _ d b lo)).elim
  · omega

#print axioms actual
#print axioms lower37
end Columns73
