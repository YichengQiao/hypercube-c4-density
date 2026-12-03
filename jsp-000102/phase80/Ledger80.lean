import Defect80

namespace Ledger80
open Core75 Fold75 Shared78
set_option maxHeartbeats 900000
set_option maxRecDepth 4800

/-- The odd squares of the edit word are exactly the even squares of g. -/
def represents (g W : Graph) :=
  ∀ x ∈ V, ∀ a b : Axis, a ≠ b →
    even (shape (on g) a b x) = !(even (shape (on W) a b x))

def xorWord (g W : Graph) : Graph := fun e => g e ^^ W e

theorem edits (g W : Graph) : diff g (xorWord g W) = on W := by
  funext x a
  have k : ∀ u v : Bool, (u ^^ (u ^^ v)) = v := by decide +kernel
  exact k _ _

theorem parity (g W : Graph) : allOdd (xorWord g W) ↔ represents g W := by
  have k : ∀ u v w z U V W Z : Bool,
      even (u^^U,v^^V,w^^W,z^^Z)=false ↔
        even (u,v,w,z) = !(even (U,V,W,Z)) := by decide +kernel
  constructor
  · intro p x hx a b ne
    exact (k _ _ _ _ _ _ _ _).mp (p x hx a b ne)
  · intro p x hx a b ne
    exact (k _ _ _ _ _ _ _ _).mpr (p x hx a b ne)

theorem cost (g W : Graph) : distance g (xorWord g W) = edgeCount W := by
  rw [← distEq, edits]
  rfl

theorem repair (g W : Graph) (p : represents g W) (sz : edgeCount W = 15) :
    allOdd (xorWord g W) ∧ distance g (xorWord g W) = 15 ∧
      diff g (xorWord g W) = on W :=
  ⟨(parity g W).mpr p, (cost g W).trans sz, edits g W⟩

def nearest (g H : Graph) :=
  allOdd H ∧ ∀ J, allOdd J → distance g H ≤ distance g J

theorem closest (g W : Graph) (p : represents g W) (sz : edgeCount W = 15)
    (lo : Empty79.low g) : nearest g (xorWord g W) := by
  obtain ⟨o,d,_⟩ := repair g W p sz
  exact ⟨o,fun J oddJ => by rw [d]; exact lo J oddJ⟩

/-- External rejection of a physical edit word, with no profile restriction. -/
def rejected (W : Graph) := ∀ g H : Graph, free g → edgeCount g = 683 →
    Defect80.scaled g = 8*53 → nearest g H → distance g H = 15 → diff g H = on W → False

theorem exclusion (g W : Graph) (hg : free g) (size : edgeCount g = 683)
    (D : Defect80.scaled g = 8*53) (lo : Empty79.low g) (sz : edgeCount W = 15)
    (nativeReject : rejected W) : ¬ represents g W := by
  intro p
  obtain ⟨_,d,e⟩ := repair g W p sz
  exact nativeReject g (xorWord g W) hg size D (closest g W p sz lo) d e

/-- At an edited edge an even word square has two or four edits.
    Each transverse direction accounts for one such square at most. -/
def loss (W : Graph) (a : Axis) (x : Nat) := Defect80.incident W a x

theorem complementary (g W : Graph) (p : represents g W) (a : Axis)
    (x : Nat) (hx : x ∈ V) : Defect80.incident g a x + loss W a x = 7 := by
  have card : ∀ i : Axis, total axes (fun b => if i=b then 0 else 1) = 7 := by
    decide +kernel
  unfold loss Defect80.incident
  rw [← add, ← card a]
  apply totalCong
  intro b _
  unfold Defect80.defect
  by_cases ne : a=b
  · simp [ne]
  rw [if_neg ne, if_neg ne, if_neg ne, p x hx a b ne]
  cases even (shape (on W) a b x) <;> rfl

def occurs (W : Graph) (k : Nat) :=
  ∃a : Axis, ∃x ∈ V, on W x a = true ∧ loss W a x = k

def minimum (W : Graph) (k : Nat) :=
  occurs W k ∧ ∀ t, occurs W t → k ≤ t

theorem minimumLoss (g W : Graph) (p : represents g W)
    (sz : edgeCount W = 15) (D : 8*53 ≤ Defect80.scaled g)
    (noZero : ¬ occurs W 0) : minimum W 1 ∨ minimum W 2 ∨ minimum W 3 := by
  obtain ⟨o,d,e⟩ := repair g W p sz
  obtain ⟨a,x,hx,sel,m⟩ := Defect80.edge g _ o D (by omega)
  rw [e] at sel
  have q := complementary g W p a x hx
  have L : occurs W (loss W a x) := ⟨a,x,hx,sel,rfl⟩
  have lift (k : Nat) (nk : ¬ occurs W k) (t : Nat) (h : occurs W t) : t ≠ k :=
    fun eq => nk (eq ▸ h)
  by_cases h1 : occurs W 1
  · exact .inl ⟨h1,fun t h => by have := lift 0 noZero t h; omega⟩
  by_cases h2 : occurs W 2
  · exact .inr (.inl ⟨h2,fun t h => by
      have := lift 0 noZero t h
      have := lift 1 h1 t h
      omega⟩)
  have lower (t : Nat) (h : occurs W t) : 3 ≤ t := by
    have := lift 0 noZero t h
    have := lift 1 h1 t h
    have := lift 2 h2 t h
    omega
  have t := lower _ L
  have eq : loss W a x = 3 := by omega
  exact .inr (.inr ⟨eq ▸ L, lower⟩)

#print axioms repair
#print axioms closest
#print axioms exclusion
#print axioms minimumLoss
end Ledger80
