import Std
namespace Leader80

-- A common prefix is fixed before any comparison is made.
def score : List Bool → Nat
  | [] => 0
  | x::xs => (if x then 2^xs.length else 0) + score xs

theorem small (xs:List Bool): score xs < 2^xs.length := by
  induction xs with
  | nil => decide
  | cons x xs ih =>
    cases x <;> simp only [score, List.length_cons, Nat.pow_succ, Bool.false_eq_true,
                           ↓reduceIte] <;> omega

-- A satisfying extension for the three clauses per active comparison.
def clauses : List Bool → List Bool → Bool → Prop
  | [], [], _ => True
  | x::xs, y::ys, t => ∃ u:Bool,
     (t=true → (x=true ∨ y=false)) ∧
     (t=true → (x=true ∨ y=true ∨ u=true)) ∧
     (t=true → (x=false ∨ y=false ∨ u=true)) ∧ clauses xs ys u
  | _, _, _ => False

theorem comparison (xs ys:List Bool)(t:Bool)(h:xs.length=ys.length):
    clauses xs ys t ↔ (t=true → score ys ≤ score xs) := by
  induction xs generalizing ys t with
  | nil => cases ys <;> simp_all [clauses,score]
  | cons x xs ih =>
    cases ys with
    | nil => simp_all
    | cons y ys =>
      have k:xs.length=ys.length:=by simpa using h
      have a:=small xs
      have b:=small ys
      simp only [clauses,ih ys _ k,score,k] at *
      cases x <;> cases y <;> cases t <;> simp_all <;> omega

theorem maximum {α:Type} (P:α→Prop) (v:α→Nat) (B:Nat)
    (has:∃x,P x) (cap:∀x,P x→v x≤B) :
    ∃x,P x ∧ ∀ y,P y → v y≤v x := by
  induction B with
  | zero =>
    obtain ⟨x,h⟩:=has
    exact ⟨x,h,fun y p => Nat.le_trans (cap y p) (Nat.zero_le _)⟩
  | succ n ih =>
    by_cases a:∃x,P x ∧ v x=n+1
    · obtain ⟨x,h,e⟩:=a
      exact ⟨x,h,fun y p=>by rw [e];exact cap y p⟩
    apply ih
    intro x h
    have b:=cap x h
    have c:v x≠n+1:=fun e=>a ⟨x,h,e⟩
    omega

-- P may restrict to a single orbit. No commutation of moves is needed.
theorem cover {α β:Type} (P:α→Prop) (move:β→α→α) (bits:α→List Bool)
    (n:Nat) (len:∀x,(bits x).length=n) (stable:∀ b x,P x→P (move b x))
    (has:∃ x,P x) : ∃x,P x ∧ ∀b,clauses (bits x) (bits (move b x)) true := by
  obtain ⟨x,h,m⟩:=maximum P (fun y=>score (bits y)) (2^n) has
    (fun y _=>by have a:=small (bits y);rw [len] at a;exact Nat.le_of_lt a)
  refine ⟨x,h,fun b=>?_⟩
  exact (comparison _ _ _ ((len x).trans (len _).symm)).mpr
    (fun _=>m _ (stable b x h))

#print axioms comparison
#print axioms cover
end Leader80
