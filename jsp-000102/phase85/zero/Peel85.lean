import Std
namespace Peel85

/-- Each entry counts incident minimum-loss and other edits on one
    square containing a positive even number of edits. -/
abbrev Cell := Nat × Nat
def red : List Cell → Nat
  | [] => 0
  | c :: l => c.1 + red l
def blue : List Cell → Nat
  | [] => 0
  | c :: l => c.2 + blue l

theorem count (L : List Cell)
    (size : ∀ c ∈ L, 2 ≤ c.1 + c.2)
    (sparse : ∀ c ∈ L, c.1 ≤ 1) :
    red L ≤ blue L ∧
    (red L = blue L → ∀ c ∈ L, c.1 = 1 ∧ c.2 = 1) := by
  induction L with
  | nil => simp [red,blue]
  | cons x l ih =>
    have hx := size x (by simp)
    have hy := sparse x (by simp)
    obtain ⟨h,g⟩ := ih (fun c hc => size c (by simp [hc]))
      (fun c hc => sparse c (by simp [hc]))
    simp only [red, blue]
    constructor
    · omega
    intro same c hc
    rcases List.mem_cons.mp hc with eq | rest
    · subst c
      omega
    · exact g (by omega) c rest

/-- Minimum loss three, cancellation 21. -/
theorem adjacent13 (L : List Cell) (r b : Nat)
    (size : ∀ c ∈ L, 2 ≤ c.1 + c.2) (n : r+b=13)
    (a : red L=3*r) (d : 4*b ≤ blue L)
    (total : red L + blue L ≤ 42) :
    ∃ c ∈ L, 2 ≤ c.1 := by
  apply Classical.byContradiction
  intro h
  have sparse : ∀ c ∈ L, c.1 ≤ 1 := by
    intro c hc
    by_cases q : 2 ≤ c.1
    · exact False.elim (h ⟨c,hc,q⟩)
    · omega
  have := (count L size sparse).1
  omega

/-- At 14 edits and cancellation 24, absence of adjacent loss-three
    edits forces a bipartite incidence graph and zero triple squares. -/
theorem exception14 (L : List Cell) (r b triples : Nat)
    (size : ∀ c ∈ L, 2 ≤ c.1 + c.2) (n : r+b=14)
    (a : red L=3*r) (d : 4*b ≤ blue L)
    (total : red L + blue L + 2*triples ≤ 48)
    (sparse : ∀ c ∈ L, c.1 ≤ 1) :
    r=8 ∧ b=6 ∧ triples=0 ∧ ∀ c ∈ L, c.1=1 ∧ c.2=1 := by
  obtain ⟨h,g⟩ := count L size sparse
  exact ⟨by omega,by omega,by omega,g (by omega)⟩

theorem schedule (x y z : Nat) (hx : 14*x ≤ 48)
    (hy : 13*y ≤ 2*(24-x)) (hz : 12*z ≤ 2*(24-x-y))
    (pick : x=3 → y=3 → z≤2) :
    21 ≤ 24-x ∧ 18 ≤ 24-x-y ∧ 16 ≤ 24-x-y-z := by
  omega

#print axioms adjacent13
#print axioms exception14
#print axioms schedule
end Peel85
