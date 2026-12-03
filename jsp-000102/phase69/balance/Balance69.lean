import Atlas69

namespace Balance69
open Atlas69
set_option maxRecDepth 16000
set_option maxHeartbeats 5000000

/-- Heavy axis 6 has one crossing per low six-bit address. -/
def holes (G : Array Nat) : Nat := (2^64 - 1) ^^^ (G[6]! % 2^64)

def half (H i : Nat) (b : Bool) : Nat :=
  ((List.range 64).filter (fun x => H.testBit x && (x.testBit i == b))).length

def periods (H : Nat) : List Nat :=
  (List.range 64).filter fun t => (t != 0) &&
    ((List.range 64).all fun x => H.testBit x == H.testBit (x ^^^ t))

def weight (t : Nat) : Nat :=
  ((List.range 6).filter (fun i => t.testBit i)).length

def shape (H : Nat) : Prop :=
  (∀ i : Fin 6, half H i.val false = 6 ∧ half H i.val true = 6) ∧
  ∃ t : Nat, periods H = [t] ∧ (weight t = 5 ∨ weight t = 6)

def masks : List Nat :=
  [0x71880e0000118, 0x118600180061880, 0x7e00018800118, 0x124480180122480]

private theorem positions :
    (catalogue.all fun z => masks.contains (holes z.1)) = true := by decide

private theorem s0 : shape 0x71880e0000118 := by
  exact ⟨by decide, 47, by decide, Or.inl (by decide)⟩
private theorem s1 : shape 0x118600180061880 := by
  exact ⟨by decide, 63, by decide, Or.inr (by decide)⟩
private theorem s2 : shape 0x7e00018800118 := by
  exact ⟨by decide, 31, by decide, Or.inl (by decide)⟩
private theorem s3 : shape 0x124480180122480 := by
  exact ⟨by decide, 63, by decide, Or.inr (by decide)⟩

theorem classification (z : Array Nat × Array Nat) (hz : z ∈ catalogue) :
    shape (holes z.1) := by
  have h := List.all_eq_true.mp positions z hz
  have h' : holes z.1 ∈ masks := by simpa using h
  simp only [masks, List.mem_cons, List.not_mem_nil, or_false] at h'
  rcases h' with e|e|e|e
  · rw [e];exact s0
  · rw [e];exact s1
  · rw [e];exact s2
  · rw [e];exact s3

theorem balanced (z : Array Nat × Array Nat) (hz : z ∈ catalogue) (i : Fin 6) (b : Bool) :
    half (holes z.1) i.val b = 6 := by
  have h := (classification z hz).1 i
  cases b
  · exact h.1
  · exact h.2

theorem uniquePeriod (z : Array Nat × Array Nat) (hz : z ∈ catalogue) :
    ∃ t : Nat, periods (holes z.1) = [t] ∧ (weight t = 5 ∨ weight t = 6) :=
  (classification z hz).2

/-- Count both incidences of horizontal edges at each fixed value of bit 6. -/
def chamber (G : Array Nat) (b : Bool) : Nat :=
  ((List.range 6).map fun i =>
    pop (if b then G[i]! / (2^64) else G[i]! % (2^64))).sum / 2

private theorem chamberChecks :
    (catalogue.all fun z => chamber z.1 false == 124 && chamber z.1 true == 124) = true := by decide

theorem sheets (z : Array Nat × Array Nat) (hz : z ∈ catalogue) (b : Bool) :
    chamber z.1 b = 124 := by
  have h := List.all_eq_true.mp chamberChecks z hz
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  cases b
  · exact h.1
  · exact h.2

private theorem quotas :
    (catalogue.all fun z => (List.range 6).all fun i => decide (40 ≤ z.2[i]!)) = true := by decide

/-- In the 248+262 case, the two five-coordinate far totals sum to
    262-(85-q_i)=177+q_i. The three price assumptions are external. -/
theorem otherCuts (z : Array Nat × Array Nat) (hz : z ∈ catalogue) (i : Fin 6) (b : Bool)
    (n X Y : Nat) (total : X + Y = 177 + z.2[i.val]!)
    (six : n ≤ 6 → X ≤ 104) (eight : n ≤ 8 → X ≤ 108) (other : Y ≤ 112) :
    13 ≤ half (holes z.1) i.val b + n ∧
    (z.2[i.val]! = 44 → 15 ≤ half (holes z.1) i.val b + n) := by
  have h := List.all_eq_true.mp (List.all_eq_true.mp quotas z hz) i.val
    (List.mem_range.mpr i.isLt)
  have low : 40 ≤ z.2[i.val]! := of_decide_eq_true h
  rw [balanced z hz i b]
  omega

#print axioms balanced
#print axioms uniquePeriod
#print axioms sheets
#print axioms otherCuts
end Balance69

