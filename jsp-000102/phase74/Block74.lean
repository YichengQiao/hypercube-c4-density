import LeanParity74
namespace Block74
open Full62 Move74 Physical66
set_option maxHeartbeats 1200000

def blocks (g : Graph) (x : Nat) (d j : Axis) :=
  d≠j ∧ ∃ z<256, let b:=write g d x true
    on b z d=true ∧ on b z j=true ∧ on b (step z d) j=true ∧ on b (step z j) d=true

def doubled (g : Graph) (p : Axis→Bool) :=
  ∀ d x, x<256 → x.testBit d.val=false → parity x=p d → on g x d=false →
    ∃ i j, i≠j ∧ blocks g x d i ∧ blocks g x d j

theorem two (g : Graph) (ok : free g) (p : Axis→Bool) (good : LeanParity74.preferred g p) :
    doubled g p :=by
  intro d x small low pref miss
  have more (i : Axis) (ne : i≠d) : ∃ j, j≠i ∧ blocks g x d j :=by
    apply Classical.byContradiction
    intro never
    refine good i d ne (x.testBit i.val) x pref ⟨small,low,rfl,miss,?_⟩
    intro u b _ k l kl ki li v
    by_cases kd:k=d
    · subst k
      exact never ⟨l,li,kl,u,b,v⟩
    by_cases ld:l=d
    · subst l
      exact never ⟨k,ki,Ne.symm kl,u,b,v.2.1,v.1,v.2.2.2,v.2.2.1⟩
    simp only [off _ _ _ _ _ _ kd,off _ _ _ _ _ _ ld] at v
    exact ok u b k l kl v
  obtain ⟨a,ha⟩ : ∃ a : Axis,a≠d:=by
    by_cases e:d=0
    · exact ⟨1,by subst d;decide⟩
    · exact ⟨0,Ne.symm e⟩
  obtain ⟨i,_,v⟩:=more a ha
  obtain ⟨j,ne,w⟩:=more i (Ne.symm v.1)
  exact ⟨i,j,Ne.symm ne,v,w⟩

theorem canonical (g : Graph) (sq : free g) (large : ∀ d,65≤direction g d)
    (p : Axis→Bool) : ∃ b : Graph, free b ∧ (∀ d,direction b d=direction g d) ∧ doubled b p:=by
  obtain ⟨b,ok,q,st⟩:=LeanParity74.representative g sq large p
  exact ⟨b,ok,q,two b ok p st⟩

#print axioms canonical
end Block74
