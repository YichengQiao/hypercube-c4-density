import Case00
import Case01
import Case02
import Case03
import Case04
import Case05
import Case06
import Case07
import Case08
import Case09
import Case10
import Case11
import Case12
import Case13
import Case14
import Case15
import Case16
import Case17
import Case18
import Case19
import Case20
import Case21
import Case22
import Case23
import Case24
import Case25
import Case26
import Case27
import Case28
import Case29
import Case30
import Case31
import Case32
import Case33
import Case34
import Case35
import Case36
import Case37
import Case38
import Dense64

namespace Facet302_64

/-- A concrete satisfying assignment of one of the 39 generated signed formulas. -/
inductive TerminalModel : Prop where
  | c00 (v : Nat → Bool) (h : Case00.Sat v Case00.full) : TerminalModel
  | c01 (v : Nat → Bool) (h : Case01.Sat v Case01.full) : TerminalModel
  | c02 (v : Nat → Bool) (h : Case02.Sat v Case02.full) : TerminalModel
  | c03 (v : Nat → Bool) (h : Case03.Sat v Case03.full) : TerminalModel
  | c04 (v : Nat → Bool) (h : Case04.Sat v Case04.full) : TerminalModel
  | c05 (v : Nat → Bool) (h : Case05.Sat v Case05.full) : TerminalModel
  | c06 (v : Nat → Bool) (h : Case06.Sat v Case06.full) : TerminalModel
  | c07 (v : Nat → Bool) (h : Case07.Sat v Case07.full) : TerminalModel
  | c08 (v : Nat → Bool) (h : Case08.Sat v Case08.full) : TerminalModel
  | c09 (v : Nat → Bool) (h : Case09.Sat v Case09.full) : TerminalModel
  | c10 (v : Nat → Bool) (h : Case10.Sat v Case10.full) : TerminalModel
  | c11 (v : Nat → Bool) (h : Case11.Sat v Case11.full) : TerminalModel
  | c12 (v : Nat → Bool) (h : Case12.Sat v Case12.full) : TerminalModel
  | c13 (v : Nat → Bool) (h : Case13.Sat v Case13.full) : TerminalModel
  | c14 (v : Nat → Bool) (h : Case14.Sat v Case14.full) : TerminalModel
  | c15 (v : Nat → Bool) (h : Case15.Sat v Case15.full) : TerminalModel
  | c16 (v : Nat → Bool) (h : Case16.Sat v Case16.full) : TerminalModel
  | c17 (v : Nat → Bool) (h : Case17.Sat v Case17.full) : TerminalModel
  | c18 (v : Nat → Bool) (h : Case18.Sat v Case18.full) : TerminalModel
  | c19 (v : Nat → Bool) (h : Case19.Sat v Case19.full) : TerminalModel
  | c20 (v : Nat → Bool) (h : Case20.Sat v Case20.full) : TerminalModel
  | c21 (v : Nat → Bool) (h : Case21.Sat v Case21.full) : TerminalModel
  | c22 (v : Nat → Bool) (h : Case22.Sat v Case22.full) : TerminalModel
  | c23 (v : Nat → Bool) (h : Case23.Sat v Case23.full) : TerminalModel
  | c24 (v : Nat → Bool) (h : Case24.Sat v Case24.full) : TerminalModel
  | c25 (v : Nat → Bool) (h : Case25.Sat v Case25.full) : TerminalModel
  | c26 (v : Nat → Bool) (h : Case26.Sat v Case26.full) : TerminalModel
  | c27 (v : Nat → Bool) (h : Case27.Sat v Case27.full) : TerminalModel
  | c28 (v : Nat → Bool) (h : Case28.Sat v Case28.full) : TerminalModel
  | c29 (v : Nat → Bool) (h : Case29.Sat v Case29.full) : TerminalModel
  | c30 (v : Nat → Bool) (h : Case30.Sat v Case30.full) : TerminalModel
  | c31 (v : Nat → Bool) (h : Case31.Sat v Case31.full) : TerminalModel
  | c32 (v : Nat → Bool) (h : Case32.Sat v Case32.full) : TerminalModel
  | c33 (v : Nat → Bool) (h : Case33.Sat v Case33.full) : TerminalModel
  | c34 (v : Nat → Bool) (h : Case34.Sat v Case34.full) : TerminalModel
  | c35 (v : Nat → Bool) (h : Case35.Sat v Case35.full) : TerminalModel
  | c36 (v : Nat → Bool) (h : Case36.Sat v Case36.full) : TerminalModel
  | c37 (v : Nat → Bool) (h : Case37.Sat v Case37.full) : TerminalModel
  | c38 (v : Nat → Bool) (h : Case38.Sat v Case38.full) : TerminalModel

theorem noTerminalModel : ¬ TerminalModel := by
  intro h
  cases h with
  | c00 v h => exact Case00.full_unsat v h
  | c01 v h => exact Case01.full_unsat v h
  | c02 v h => exact Case02.full_unsat v h
  | c03 v h => exact Case03.full_unsat v h
  | c04 v h => exact Case04.full_unsat v h
  | c05 v h => exact Case05.full_unsat v h
  | c06 v h => exact Case06.full_unsat v h
  | c07 v h => exact Case07.full_unsat v h
  | c08 v h => exact Case08.full_unsat v h
  | c09 v h => exact Case09.full_unsat v h
  | c10 v h => exact Case10.full_unsat v h
  | c11 v h => exact Case11.full_unsat v h
  | c12 v h => exact Case12.full_unsat v h
  | c13 v h => exact Case13.full_unsat v h
  | c14 v h => exact Case14.full_unsat v h
  | c15 v h => exact Case15.full_unsat v h
  | c16 v h => exact Case16.full_unsat v h
  | c17 v h => exact Case17.full_unsat v h
  | c18 v h => exact Case18.full_unsat v h
  | c19 v h => exact Case19.full_unsat v h
  | c20 v h => exact Case20.full_unsat v h
  | c21 v h => exact Case21.full_unsat v h
  | c22 v h => exact Case22.full_unsat v h
  | c23 v h => exact Case23.full_unsat v h
  | c24 v h => exact Case24.full_unsat v h
  | c25 v h => exact Case25.full_unsat v h
  | c26 v h => exact Case26.full_unsat v h
  | c27 v h => exact Case27.full_unsat v h
  | c28 v h => exact Case28.full_unsat v h
  | c29 v h => exact Case29.full_unsat v h
  | c30 v h => exact Case30.full_unsat v h
  | c31 v h => exact Case31.full_unsat v h
  | c32 v h => exact Case32.full_unsat v h
  | c33 v h => exact Case33.full_unsat v h
  | c34 v h => exact Case34.full_unsat v h
  | c35 v h => exact Case35.full_unsat v h
  | c36 v h => exact Case36.full_unsat v h
  | c37 v h => exact Case37.full_unsat v h
  | c38 v h => exact Case38.full_unsat v h

/-- One of the two 64-bit horizontal heavy-axis masks. Only x<64 is used. -/
def halfPeriod (mask : Nat → Bool) (t : Nat) : Prop :=
  ∀ x∈List.range 64, mask x = mask (x ^^^ t)

def pickHalf (low high : Nat → Bool) (b : Bool) : Nat → Bool :=
  if b then high else low

/-- Translation on the seven position bits, written as the last bit and six low bits. -/
def maskPeriod (low high : Nat → Bool) (swap : Bool) (t : Fin 64) : Prop :=
  ∀ b : Bool, ∀ x∈List.range 64,
    pickHalf low high b x = pickHalf low high (b ^^ swap) (x ^^^ t.val)

def KnownHalf (low : Nat → Bool) : Prop :=
  ∃ i : Fin 20, ∀ x∈List.range 64, low x = (Dense64.word i.val 6).testBit x

private theorem tableWeight (i : Fin 20) :
    Dense64.weight (fun x => (Dense64.word i.val 6).testBit x) = 38 := by
  native_decide +revert

private theorem boundedXor (x t : Fin 64) : x.val ^^^ t.val < 64 := by
  native_decide +revert

/-- The catalogue of 20 normalized near halves and the numerical board coverage
are explicit data hypotheses. The imported refutations supply every final case. -/
theorem aperiodic_of_coverage (low high : Nat → Bool)
    (heavyTotal : Dense64.weight low + Dense64.weight high = 88)
    (known : KnownHalf low)
    (extensionCoverage : halfPeriod low 56 → halfPeriod high 56 → TerminalModel) :
    ∀ swap : Bool, ∀ t : Fin 64, maskPeriod low high swap t → swap = false ∧ t.val = 0 := by
  obtain ⟨i, known⟩ := known
  have lw : Dense64.weight low = 38 := by
    rw [← tableWeight i]
    unfold Dense64.weight
    apply congrArg List.sum
    apply List.map_congr_left
    intro x hx
    exact congrArg Bool.toNat (known x hx)
  have hw : Dense64.weight high = 50 := by omega
  intro swap t h
  cases swap with
  | true =>
    exact False.elim ((Dense64.noSwappedPeriod low high lw hw t) (by
      intro x hx
      simpa [pickHalf] using h false x hx))
  | false =>
    have lp : Dense64.period i.val t.val = true := by
      apply List.all_eq_true.mpr
      intro x hx
      apply beq_iff_eq.mpr
      rw [← known x hx, ← known (x ^^^ t.val)
        (List.mem_range.mpr (boundedXor ⟨x, List.mem_range.mp hx⟩ t))]
      simpa [pickHalf] using h false x hx
    rcases (Dense64.survivingTranslations i t).mp lp with h0 | ⟨ht, _, _⟩
    · exact ⟨rfl,h0⟩
    · apply False.elim
      apply noTerminalModel
      apply extensionCoverage
      · intro x hx
        simpa [pickHalf, ht] using h false x hx
      · intro x hx
        simpa [pickHalf, ht] using h true x hx

#print axioms aperiodic_of_coverage
end Facet302_64
