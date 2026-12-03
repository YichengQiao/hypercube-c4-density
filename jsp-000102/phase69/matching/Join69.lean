import Std

namespace Join69

abbrev Site := Fin 64
abbrev Axis := Fin 6
abbrev Sheet := Axis → Site → Prop
abbrev Sites := Site → Prop

/-- The low six bits give the ordinary address. The two other bits are
    the heavy layer and the outer shore. -/
def step (x : Site) (d : Axis) : Site :=
  ⟨(x.val ^^^ 2^d.val) % 64, Nat.mod_lt _ (by decide)⟩

structure Graph where
  side : Bool → Bool → Sheet
  heavy : Bool → Sites
  outer : Bool → Sites

inductive Face where
  | ordinary (o h : Bool) (i j : Axis) (different : i ≠ j) (x : Site)
  | withHeavy (o : Bool) (i : Axis) (x : Site)
  | withOuter (h : Bool) (i : Axis) (x : Site)
  | heavyOuter (x : Site)

def Full (g : Graph) : Face → Prop
  | .ordinary o h i j _ x =>
      g.side o h i x ∧ g.side o h j x ∧ g.side o h i (step x j) ∧ g.side o h j (step x i)
  | .withHeavy o i x =>
      g.side o false i x ∧ g.side o true i x ∧ g.heavy o x ∧ g.heavy o (step x i)
  | .withOuter h i x =>
      g.side false h i x ∧ g.side true h i x ∧ g.outer h x ∧ g.outer h (step x i)
  | .heavyOuter x => g.outer false x ∧ g.outer true x ∧ g.heavy true x ∧ g.heavy false x

def Independent (a b : Sheet) (s : Sites) : Prop :=
  ∀ i x, ¬ (a i x ∧ b i x ∧ s x ∧ s (step x i))

/-- The three independent-set tests and the sitewise three-way obstruction
    are exactly the still unchecked coordinate squares. -/
theorem squareFree_iff_three (g : Graph)
    (ordinary : ∀ o h i j hij x, ¬ Full g (.ordinary o h i j hij x))
    (nearHeavy : ∀ i x, ¬ Full g (.withHeavy false i x)) :
    (∀ f, ¬ Full g f) ↔
      (∀ h, Independent (g.side false h) (g.side true h) (g.outer h)) ∧
      Independent (g.side true false) (g.side true true) (g.heavy true) ∧
      (∀ x, g.outer false x → g.outer true x → g.heavy true x → ¬ g.heavy false x) := by
  constructor
  · intro allFaces
    exact ⟨fun h i x => allFaces (.withOuter h i x),
      fun i x => allFaces (.withHeavy true i x),
      fun x a b c d => allFaces (.heavyOuter x) ⟨a,b,c,d⟩⟩
  · rintro ⟨out, far, triple⟩ f
    cases f with
    | ordinary o h i j hne x => exact ordinary o h i j hne x
    | withOuter h i x => exact out h i x
    | withHeavy o i x => cases o with
                          | false => exact nearHeavy i x
                          | true => exact far i x
    | heavyOuter x => rintro ⟨a,b,c,d⟩; exact triple x a b c d

#print axioms squareFree_iff_three

end Join69

