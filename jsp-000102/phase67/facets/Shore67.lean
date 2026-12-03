import Std

namespace Shore67

abbrev V := Fin 64
def wt (x : Nat) : Nat := ((List.range 6).filter (fun i => x.testBit i)).length
def dx (x y : V) : Nat := x.val ^^^ y.val
def far (x y : V) : Bool := x < y && 4 ≤ wt (dx x y)
def sites (b : Nat) := (List.finRange 64).filter (fun x => wt x.val % 2 == b)
def avoids (y m x : V) : Bool :=
  x != y && (wt (dx x y) != 2 || (m.val &&& dx x y) != dx x y)

/-- Searches increasing sets with all pair distances at least four. -/
def choose : Nat → List V → Bool
  | 0, _ => true
  | n+1, pool => pool.any (fun x => choose n (pool.filter (far x)))

theorem covered (xs pool : List V) (inside : ∀ x ∈ xs, x ∈ pool)
    (dist : xs.Pairwise (fun x y => far x y = true)) :
    choose xs.length pool = true := by
  induction xs generalizing pool with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨head, tail⟩ := List.pairwise_cons.mp dist
    apply List.any_eq_true.mpr
    refine ⟨x, inside x (by simp), ih _ ?_ tail⟩
    intro y hy
    exact List.mem_filter.mpr ⟨inside y (by simp [hy]), head y hy⟩

private theorem capTable (b : Fin 2) : choose 5 (sites b.val) = false := by
  native_decide +revert
private theorem fiveTable (y m : V) (h : wt m.val = 5) :
    choose 4 ((sites (wt y.val % 2)).filter (avoids y m)) = false := by
  native_decide +revert

/-- The graph gives its six incident bits at every address. A forbidden diagonal
    pair is exactly a complete square, using ordinary consistent edge masks. -/
def SquareFree (G : V → V) : Prop :=
  ∀ x y, wt (dx x y) = 2 →
    ¬ ((G x).val &&& dx x y = dx x y ∧ (G y).val &&& dx x y = dx x y)

private theorem maskAll (u : V) : 63 &&& u.val = u.val := by native_decide +revert
private theorem diffBound (x y : V) : dx x y < 64 := by native_decide +revert
private theorem separate (x y : V) (ord : x < y)
    (same : wt x.val % 2 = wt y.val % 2) (nonadj : wt (dx x y) ≠ 2) :
    far x y = true := by native_decide +revert

def Fulls (G : V → V) (b : Nat) := (sites b).filter (fun x => (G x).val == 63)

private theorem sorted (b : Fin 2) : (sites b.val).Pairwise (· < ·) := by native_decide +revert

private theorem apart (G : V → V) (legal : SquareFree G) (b : Fin 2) :
    (Fulls G b).Pairwise (fun x y => far x y = true) := by
  have ord := (sorted b).sublist (List.filter_sublist (p := fun x => (G x).val == 63))
  change (Fulls G b).Pairwise (· < ·) at ord
  apply List.Pairwise.imp_of_mem (l := Fulls G b) _ ord
  intro x y hx hy lt
  have facts (u : V) (hu : u ∈ Fulls G b) : wt u.val % 2 = b.val ∧ (G u).val = 63 := by
    have ht := List.mem_filter.mp hu
    exact ⟨by simpa using (List.mem_filter.mp ht.1).2, by simpa using ht.2⟩
  have ex := facts x hx
  have ey := facts y hy
  refine separate x y lt (ex.1.trans ey.1.symm) ?_
  intro hd
  have mask := maskAll ⟨_, diffBound x y⟩
  exact legal x y hd ⟨by simpa [ex.2] using mask, by simpa [ey.2] using mask⟩

theorem fourMax (G : V → V) (legal : SquareFree G) (b : Fin 2) :
    (Fulls G b).length ≤ 4 := by
  apply Classical.byContradiction
  intro too
  let xs := (Fulls G b).take 5
  have n : xs.length = 5 := by simp [xs, Nat.min_eq_left (by omega : 5 ≤ (Fulls G b).length)]
  have pr := covered xs (sites b) (fun x hx =>
    (List.mem_filter.mp (List.mem_of_mem_take hx : x ∈ Fulls G b)).1)
    ((apart G legal b).sublist (List.take_sublist ..))
  rw [n, capTable] at pr
  contradiction

theorem fourNoFive (G : V → V) (legal : SquareFree G) (y : V)
    (five : wt (G y).val = 5) :
    (Fulls G (wt y.val % 2)).length ≤ 3 := by
  let b : Fin 2 := ⟨wt y.val % 2, Nat.mod_lt _ (by decide)⟩
  apply Classical.byContradiction
  intro too
  let xs := (Fulls G b).take 4
  have nn : wt 63 = 6 := by decide
  have n : xs.length = 4 := by
    have hh : 4 ≤ (Fulls G b).length := by change 4 ≤ (Fulls G (wt y.val % 2)).length; omega
    simp [xs, Nat.min_eq_left hh]
  have pr := covered xs ((sites b).filter (avoids y (G y))) (by
    intro x hx
    have h := List.mem_filter.mp (List.mem_of_mem_take hx : x ∈ Fulls G b)
    have full : (G x).val = 63 := by simpa using h.2
    apply List.mem_filter.mpr
    refine ⟨h.1, ?_⟩
    have neq : x ≠ y := by intro eq; subst x; rw [full, nn] at five; contradiction
    simp only [avoids, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne]
    refine ⟨neq, ?_⟩
    by_cases hd : wt (dx x y) = 2
    · right
      intro both
      have mask := maskAll ⟨_, diffBound x y⟩
      exact legal x y hd ⟨by simpa [full] using mask, both⟩
    · exact Or.inl hd)
    ((apart G legal b).sublist (List.take_sublist ..))
  rw [n, fiveTable y (G y) five] at pr
  contradiction

#print axioms fourMax
#print axioms fourNoFive
end Shore67
