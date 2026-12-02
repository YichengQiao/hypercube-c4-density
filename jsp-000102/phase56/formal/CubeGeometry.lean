import Std

namespace CubeGeometry

abbrev Direction := Fin 8
abbrev Vertex := Direction → Bool
abbrev EdgeRelation := Vertex → Vertex → Prop

def flip (v : Vertex) (i : Direction) : Vertex :=
  fun t => if t = i then !(v t) else v t

def Adjacent (v w : Vertex) : Prop := ∃ i, w = flip v i
def Undirected (E : EdgeRelation) : Prop := ∀ u v, E u v → E v u
def SubcubeEdges (E : EdgeRelation) : Prop := ∀ u v, E u v → Adjacent u v

/-- Neighbouring vertices of a cycle are distinct by single-bit adjacency.
The two inequalities below require that the two pairs of opposites are
distinct as well. -/
def HasC4 (E : EdgeRelation) : Prop :=
  ∃ a b c d, a ≠ c ∧ b ≠ d ∧ E a b ∧ E b c ∧ E c d ∧ E d a

def SquareAt (E : EdgeRelation) (a : Vertex) (i j : Direction) : Prop :=
  E a (flip a i) ∧ E (flip a i) (flip (flip a i) j) ∧
  E (flip (flip a i) j) (flip a j) ∧ E (flip a j) a

def HasCoordinateSquare (E : EdgeRelation) : Prop :=
  ∃ a i j, i ≠ j ∧ SquareAt E a i j

/-- One base vertex per coordinate face and one order per dimension pair. -/
def HasCanonicalSquare (E : EdgeRelation) : Prop :=
  ∃ (a : Vertex) (i j : Direction),
    i.val < j.val ∧ a i = false ∧ a j = false ∧ SquareAt E a i j

private theorem neg_ne_self (b : Bool) : (!b) ≠ b := by
  cases b <;> decide

theorem adjacent_ne {v w : Vertex} (h : Adjacent v w) : v ≠ w := by
  obtain ⟨i, rfl⟩ := h
  intro eq
  apply neg_ne_self (v i)
  simpa [flip] using (congrFun eq i).symm

@[simp] theorem flip_flip (v : Vertex) (i : Direction) :
    flip (flip v i) i = v := by
  funext t
  by_cases h : t = i <;> simp [flip, h]

theorem flip_comm (v : Vertex) (i j : Direction) :
    flip (flip v i) j = flip (flip v j) i := by
  funext t
  by_cases hi : t = i <;> by_cases hj : t = j
  · simp only [flip, if_pos hi, if_pos hj]
  · simp only [flip, if_pos hi, if_neg hj]
  · simp only [flip, if_neg hi, if_pos hj]
  · simp only [flip, if_neg hi, if_neg hj]

private theorem opposite_ne (v : Vertex) {i j : Direction} (h : i ≠ j) :
    v ≠ flip (flip v i) j := by
  intro eq
  apply neg_ne_self (v i)
  simpa [flip, h] using (congrFun eq i).symm

private theorem neighbours_ne (v : Vertex) {i j : Direction} (h : i ≠ j) :
    flip v i ≠ flip v j := by
  intro eq
  apply neg_ne_self (v i)
  simpa [flip, h] using congrFun eq i

/-- A closed four-step walk with distinct opposite vertices must turn back
in its first direction at step three. If the third direction differed from
both preceding ones, two distinct coordinates would still be flipped at the
start of the last step. -/
private theorem third_direction (v : Vertex) (i j k l : Direction)
    (hij : i ≠ j) (hjk : j ≠ k)
    (closed : flip (flip (flip v i) j) k = flip v l) : k = i := by
  by_cases hki : k = i
  · exact hki
  · have hil : i = l := by
      by_cases hil : i = l
      · exact hil
      · apply False.elim
        apply neg_ne_self (v i)
        simpa [flip, hij, Ne.symm hki, hil] using congrFun closed i
    have hjl : j = l := by
      by_cases hjl : j = l
      · exact hjl
      · apply False.elim
        apply neg_ne_self (v j)
        simpa [flip, Ne.symm hij, hjk, hjl] using congrFun closed j
    exact False.elim (hij (hil.trans hjl.symm))

theorem hasC4_iff_coordinate {E : EdgeRelation} (sub : SubcubeEdges E) :
    HasC4 E ↔ HasCoordinateSquare E := by
  constructor
  · rintro ⟨a, b, c, d, hac, hbd, ab, bc, cd, da⟩
    obtain ⟨i, rfl⟩ := sub a b ab
    obtain ⟨j, rfl⟩ := sub _ c bc
    obtain ⟨k, rfl⟩ := sub _ d cd
    obtain ⟨l, last⟩ := sub _ a da
    have hij : i ≠ j := by
      intro eq
      subst j
      exact hac (flip_flip a i).symm
    have hjk : j ≠ k := by
      intro eq
      subst k
      exact hbd (flip_flip (flip a i) j).symm
    have closed : flip (flip (flip a i) j) k = flip a l := by
      simpa only [flip_flip] using (congrArg (fun v => flip v l) last).symm
    have e := third_direction a i j k l hij hjk closed
    subst k
    have corner : flip (flip (flip a i) j) i = flip a j := by
      rw [flip_comm (flip a i) j i, flip_flip]
    exact ⟨a, i, j, hij, ab, bc, corner ▸ cd, corner ▸ da⟩
  · rintro ⟨a, i, j, hij, ab, bc, cd, da⟩
    exact ⟨a, flip a i, flip (flip a i) j, flip a j,
           opposite_ne a hij, neighbours_ne a hij, ab, bc, cd, da⟩

private theorem square_swap {E : EdgeRelation} (sym : Undirected E)
    {a : Vertex} {i j : Direction} (h : SquareAt E a i j) : SquareAt E a j i := by
  unfold SquareAt
  rw [flip_comm a j i]
  exact ⟨sym _ _ h.2.2.2, sym _ _ h.2.2.1, sym _ _ h.2.1, sym _ _ h.1⟩

private theorem square_flip_first {E : EdgeRelation} (sym : Undirected E)
    {a : Vertex} {i j : Direction} (h : SquareAt E a i j) :
    SquareAt E (flip a i) i j := by
  unfold SquareAt
  rw [flip_flip]
  exact ⟨sym _ _ h.1, sym _ _ h.2.2.2, sym _ _ h.2.2.1, sym _ _ h.2.1⟩

private theorem clear_first {E : EdgeRelation} (sym : Undirected E)
    {a : Vertex} {i j : Direction} (h : SquareAt E a i j) :
    ∃ b, b i = false ∧ SquareAt E b i j ∧ ∀ t, t ≠ i → b t = a t := by
  cases hb : a i with
  | false => exact ⟨a, hb, h, fun _ _ => rfl⟩
  | true =>
      exact ⟨flip a i, by simp [flip, hb], square_flip_first sym h,
             fun t ht => by simp [flip, ht]⟩

theorem hasC4_iff_canonical {E : EdgeRelation} (sub : SubcubeEdges E) (sym : Undirected E) :
    HasC4 E ↔ HasCanonicalSquare E := by
  rw [hasC4_iff_coordinate sub]
  constructor
  · rintro ⟨a, i, j, hij, h⟩
    obtain ⟨b, bi, hb, _⟩ := clear_first sym h
    obtain ⟨c, cj, hc, rest⟩ := clear_first sym (square_swap sym hb)
    have ci : c i = false := (rest i hij).trans bi
    by_cases lt : i.val < j.val
    · exact ⟨c, i, j, lt, ci, cj, square_swap sym hc⟩
    · have hne : i.val ≠ j.val := fun eq => hij (Fin.ext eq)
      exact ⟨c, j, i, by omega, cj, ci, hc⟩
  · rintro ⟨a, i, j, lt, _, _, h⟩
    exact ⟨a, i, j, fun eq => by subst j; omega, h⟩

theorem noC4_iff_all_faces {E : EdgeRelation} (sub : SubcubeEdges E) (sym : Undirected E) :
    (¬ HasC4 E) ↔ (∀ (a : Vertex) (i j : Direction), i.val < j.val → a i = false → a j = false →
                     ¬ SquareAt E a i j) := by
  constructor
  · intro noCycle a i j ij ai aj sq
    exact noCycle ((hasC4_iff_canonical sub sym).mpr ⟨a, i, j, ij, ai, aj, sq⟩)
  · intro allFaces cycle
    obtain ⟨a, i, j, ij, ai, aj, sq⟩ := (hasC4_iff_canonical sub sym).mp cycle
    exact allFaces a i j ij ai aj sq

end CubeGeometry
