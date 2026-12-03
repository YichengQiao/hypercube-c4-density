import Std

namespace Star74
variable {V : Type} [BEq V] [LawfulBEq V]

def Independent (E : V → V → Prop) (xs : List V) : Prop :=
  ∀ x ∈ xs, ∀ y ∈ xs, ¬ E x y

-- A set of sites can lose at most one member at a specified centre.
theorem excise (xs cs : List V) (unique : xs.Nodup) :
    ∃ ys : List V, ys.Nodup ∧ (∀ x ∈ ys, x ∈ xs ∧ x ∉ cs) ∧
      xs.length ≤ ys.length + cs.length := by
  induction cs generalizing xs with
  | nil =>
      exact ⟨xs, unique, by simp, by simp⟩
  | cons a tail ih =>
      obtain ⟨ys, hu, hs, hl⟩ := ih (xs.erase a) (unique.erase a)
      have hsize : xs.length ≤ (xs.erase a).length + 1 := by
        by_cases ha : a ∈ xs
        · rw [List.length_erase_of_mem ha]
          omega
        · rw [List.erase_of_not_mem ha]
          omega
      refine ⟨ys, hu, ?_, ?_⟩
      · intro x hx
        obtain ⟨hx', hout⟩ := hs x hx
        have hn : x ≠ a := by
          intro he
          subst x
          exact unique.not_mem_erase hx'
        exact ⟨List.mem_of_mem_erase hx', by simp [hn, hout]⟩
      · simp only [List.length_cons]
        omega

-- E and F are conflict graphs, e.g. intersections of two prescribed shores.
theorem transfer (E F : V → V → Prop) (cs : List V)
    (outside : ∀ x y, x ∉ cs → y ∉ cs → F x y → E x y)
    (xs : List V) (unique : xs.Nodup) (h : Independent E xs) :
    ∃ ys : List V, ys.Nodup ∧ Independent F ys ∧
      xs.length ≤ ys.length + cs.length := by
  obtain ⟨ys, hy, sub, len⟩ := excise xs cs unique
  refine ⟨ys, hy, ?_, len⟩
  intro x hx y hy f
  obtain ⟨i,j⟩ := sub x hx
  obtain ⟨p,q⟩ := sub y hy
  exact h x i y p (outside x y j q f)

-- Promoting a strictly smaller legal star earns one or more horizontal
-- edges. That pays for the joining site it could endanger.
theorem dominates (E F : V → V → Prop) (cs : List V)
    (outside : ∀ x y, x ∉ cs → y ∉ cs → F x y → E x y)
    (before after cap : Nat) (gain : before + cs.length ≤ after)
    (proof : ∀ ys, ys.Nodup → Independent F ys → after + ys.length ≤ cap)
    (xs : List V) (unique : xs.Nodup) (h : Independent E xs) :
    before + xs.length ≤ cap := by
  obtain ⟨ys, hu, hs, hl⟩ := transfer E F cs outside xs unique h
  have hc := proof ys hu hs
  omega

-- Charging the number of altered stars to a base placement gives a
-- second reduction. No assumptions on maximum matching algorithms are made.
theorem baseBound (E F : V → V → Prop) (cs : List V)
    (outside : ∀ x y, x ∉ cs → y ∉ cs → F x y → E x y)
    (quota : Nat)
    (proof : ∀ ys, ys.Nodup → Independent F ys → ys.length ≤ quota)
    (xs : List V) (unique : xs.Nodup) (h : Independent E xs) :
    xs.length ≤ quota + cs.length := by
  obtain ⟨ys, hu, hs, hl⟩ := transfer E F cs outside xs unique h
  have hc := proof ys hu hs
  omega

#print axioms Star74.dominates
#print axioms Star74.baseBound

section Patching
variable {Face Edge Center : Type}
def Clean (inside : Face → Edge → Prop) (a : Edge → Prop) : Prop :=
  ∀ f, ∃ e, inside f e ∧ ¬ a e

-- An individual legal edit never interacts with another edit on a face
-- meeting just one patch. For stars, separation in Hamming distance
-- implies the pairwise disjointness premise on faces.
theorem patch
    (inside : Face → Edge → Prop) (touch : Center → Edge → Prop)
    (base joined : Edge → Prop) (one : Center → Edge → Prop)
    (sep : ∀ f x y c d, inside f x → inside f y →
              touch c x → touch d y → c = d)
    (outside : ∀ c e, ¬ touch c e → (one c e ↔ base e))
    (alone : ∀ e, (∀ c, ¬ touch c e) → (joined e ↔ base e))
    (edited : ∀ c e, touch c e → (joined e ↔ one c e))
    (hb : Clean inside base) (hc : ∀ c, Clean inside (one c)) :
    Clean inside joined := by
  intro f
  by_cases near : ∃ x c, inside f x ∧ touch c x
  · obtain ⟨x,c,hx,t⟩ := near
    obtain ⟨y,hy,hmissing⟩ := hc c f
    refine ⟨y,hy,?_⟩
    by_cases localHit : touch c y
    · exact fun h => hmissing ((edited c y localHit).1 h)
    · have none : ∀ d, ¬ touch d y := by
        intro d hd
        have eq := sep f x y c d hx hy t hd
        subst d
        exact localHit hd
      exact fun h => hmissing ((outside c y localHit).2 ((alone y none).1 h))
  · obtain ⟨x,hx,hmissing⟩ := hb f
    have none : ∀ c, ¬ touch c x := by
      intro c hc'
      exact near ⟨x,c,hx,hc'⟩
    exact ⟨x,hx,fun h => hmissing ((alone x none).1 h)⟩

#print axioms Star74.patch
end Patching
end Star74
