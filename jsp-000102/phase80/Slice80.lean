import Ledger80

namespace Slice80
open Core75 Fold75 Shared78 Ledger80
def previous (k l s : Nat) : Prop :=
 (k=3 ∧ ((l=8 ∧ s=4) ∨ (l=9 ∧ s=3) ∨ (l=10 ∧ (s=2 ∨ s=4)))) ∨
 (k=4 ∧ ((l=7 ∧ s=4) ∨ (l=9 ∧ s=4) ∨ (l=10 ∧ (s=1 ∨ s=3))))

theorem rows (k l s : Nat) (a : 3 ≤ k ∧ k ≤ 4) (b : l ≤ 10) (v : s ≤ 4)
    (floor : 15 ≤ k+l+s) (odd : (k+l+s)%2=1) :
    previous k l s ∨ (k=4 ∧ l=8 ∧ s=3) ∨ (k=4 ∧ l=9 ∧ s=2) := by
  unfold previous
  omega

-- n is the projected upper size, u its intersection with the four lower edits.
theorem projected (n u : Nat) (floor : 15 ≤ 4+n) (overlap : u ≤ 4)
    (nine : 4+n=9+2*u) : (n=11 ∧ u=3) ∨ (n=13 ∧ u=4) := by
  omega

def covered (g : Graph) : Prop :=
  ∃ W : Graph, edgeCount W=15 ∧ represents g W ∧ rejected W

-- The geometric normalization and both physical-cover premises are external.
theorem finish (g : Graph) (hg : free g) (size : edgeCount g=683)
    (D : Defect80.scaled g=8*53) (lo : Empty79.low g)
    (k l s : Nat) (a : 3 ≤ k ∧ k ≤ 4) (b : l ≤ 10) (v : s ≤ 4)
    (floor : 15 ≤ k+l+s) (odd : (k+l+s)%2=1) (old : ¬ previous k l s)
    (three : k=4 → l=8 → s=3 → covered g)
    (two : k=4 → l=9 → s=2 → covered g) : False := by
  have cover : covered g := by
    rcases rows k l s a b v floor odd with z | ⟨x,y,z⟩ | ⟨x,y,z⟩
    · exact (old z).elim
    · exact three x y z
    · exact two x y z
  obtain ⟨W,w,p,r⟩ := cover
  exact exclusion g W hg size D lo w r p

#print axioms rows
#print axioms projected
#print axioms finish
end Slice80
