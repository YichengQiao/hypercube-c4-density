import Rect85
namespace Price87
open Rect85
set_option maxHeartbeats 350000

/-- A disjoint list of conflicts for a real choice of sites. -/
structure ProofOfLoss (keep : Nat → Bool) (sites : List Nat) where
  pairs : List (Nat × Nat)
  rest : List Nat
  cover : (endpoints pairs ++ rest).Perm sites
  clean : ∀ p ∈ pairs, ¬ (keep p.1 = true ∧ keep p.2 = true)

theorem lengthEnd (p : List (Nat × Nat)) : (endpoints p).length = 2 * p.length := by
  induction p with
  | nil => rfl
  | cons a p ih => simp only [endpoints, List.length_cons, ih]; omega

theorem lengthProof {s v} (m : ProofOfLoss s v) :
    2 * m.pairs.length + m.rest.length = v.length := by
  have h := m.cover.length_eq
  simpa only [List.length_append, lengthEnd] using h

theorem charge {s v} (m : ProofOfLoss s v) :
    count s v + m.pairs.length ≤ v.length := by
  have h := (exposed s v m.rest m.pairs m.cover m.clean).1
  have k := lengthProof m
  omega

/-- One common-graph and one original-label matching on the same join sites.
    The scalar floor may be the minimum of the original label prices. -/
structure Chamber where
  sites : List Nat
  width : sites.length = 32
  keep : Nat → Bool
  common : ProofOfLoss keep sites
  original : ProofOfLoss keep sites
  price : Nat
  lower : price ≤ original.pairs.length

def loss (u : Chamber) := max u.common.pairs.length u.price
def kept (u : Chamber) := count u.keep u.sites
def force (u : Chamber) (x : Nat) : Prop :=
  loss u = u.common.pairs.length ∧
    ∃ m : ProofOfLoss u.keep u.sites, m.pairs.length = u.common.pairs.length ∧ x ∈ m.rest

theorem chamber (u : Chamber) : kept u + loss u ≤ 32 := by
  have a := charge u.common
  have b := charge u.original
  have c := u.lower
  have d := u.width
  unfold kept loss
  omega

theorem unforced (u : Chamber) (hi : u.common.pairs.length < u.price) :
    ∀ x, ¬ force u x := by
  intro x h
  have eq := h.1
  unfold loss at eq
  omega

theorem tight (u : Chamber) (e : kept u + loss u = 32) (x : Nat) (f : force u x) :
    u.keep x = true := by
  obtain ⟨q,m,h,hx⟩ := f
  have a := lengthProof m
  have d := u.width
  unfold kept at e
  exact (exposed _ _ _ _ m.cover m.clean).2 (by omega) x hx

def fourSum (f : Chamber → Nat) (u v w z : Chamber) := f u + f v + f w + f z
theorem four (u v w z : Chamber) (joins : 85 ≤ fourSum kept u v w z) :
    fourSum loss u v w z ≤ 43 ∧
    (fourSum loss u v w z = 43 → ∀ t ∈ [u,v,w,z], ∀ x, force t x → t.keep x = true) := by
  have a := chamber u
  have b := chamber v
  have c := chamber w
  have d := chamber z
  unfold fourSum at *
  refine ⟨by omega, ?_⟩
  intro sat t mem x h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  have ok : kept t + loss t = 32 := by
    rcases mem with rfl | rfl | rfl | rfl <;> omega
  exact tight t ok x h

/-- Two ways to split the same halves. Only the disjoint halves are summed. -/
theorem twoViews (a b c d e f g h : Chamber)
    (left : kept a + kept b = kept e + kept f)
    (right : kept c + kept d = kept g + kept h)
    (joins : 85 ≤ fourSum kept a b c d) :
    max (loss a + loss b) (loss e + loss f) +
    max (loss c + loss d) (loss g + loss h) ≤ 43 := by
  have a1 := chamber a
  have b1 := chamber b
  have c1 := chamber c
  have d1 := chamber d
  have e1 := chamber e
  have f1 := chamber f
  have g1 := chamber g
  have h1 := chamber h
  unfold fourSum at joins
  omega
theorem mixed (a b c d : Nat) (ab : a+b ≤ 43) (cd : c+d ≤ 43) :
    max a c + max b d ≤ 43 ↔ a+d ≤ 43 ∧ c+b ≤ 43 := by omega
#print axioms chamber
#print axioms unforced
#print axioms four
#print axioms twoViews
#print axioms mixed
end Price87
