import Result72

namespace Odd72
open Holes68.Physical LocalCaps63
set_option maxHeartbeats 1000000

theorem minAtMost40 (cover : PhysicalCover Holes68.Far72.cases)
    (h : Nat) (a b : Mask) (hh : 52 ≤ heavy h) (hf : squareFree h a b) :
    ∃ d, d < 6 ∧ counts a b d ≤ 40 := by
  apply Classical.byContradiction
  intro no
  let q : Vector := fun _ => 41
  have w : weak q (counts a b) := by
    intro d hd
    by_cases small : counts a b d ≤ 40
    · exact False.elim (no ⟨d,hd,small⟩)
    · change 41 ≤ counts a b d
      omega
  obtain ⟨p,hp,⟨c⟩⟩ := cover h a b q hh hf w (by intro _ _;change 41 % 2 = 1;decide)
    (by intro _ _;change 39 ≤ 41 ∧ 41 ≤ 43;omega) rfl
  obtain ⟨fr,gl⟩ := transport c a b hf w
  exact Holes68.Far72.noPhysicalBoard p hp _ _ fr gl

def evenBit (v : Vector) (d : Nat) : Nat := 1 - v d % 2
def evens (v : Vector) := total (evenBit v)
def odds (v : Vector) := total (fun d => v d % 2)

private theorem totalAdd (v w : Vector) :
    total (fun d => v d + w d) = total v + total w := by
  simp only [total]
  omega

private theorem atMostTotal (v : Vector) (d : Nat) (hd : d<6) : v d ≤ total v := by
  have p : d=0 ∨ d=1 ∨ d=2 ∨ d=3 ∨ d=4 ∨ d=5 := by omega
  rcases p with rfl|rfl|rfl|rfl|rfl|rfl <;> unfold total <;> omega

private theorem agree (v w : Vector) (same : ∀ d<6, v d = w d) : total v=total w := by
  unfold total
  rw [same 0 (by decide),same 1 (by decide),same 2 (by decide),
    same 3 (by decide),same 4 (by decide),same 5 (by decide)]

theorem excessNeedsEven (cover : PhysicalCover Holes68.Far72.cases) (caps : CapacityInput)
    (h : Nat) (a b : Mask) (hh : 52 ≤ heavy h) (hf : squareFree h a b) :
    total (counts a b) ≤ 244 + evens (counts a b) := by
  let v := counts a b
  have hc : capacity v := caps h a b hh hf
  change total v ≤ 244 + evens v
  by_cases bad : total v > 244 + evens v
  · let u : Vector := fun d => v d - evenBit v d
    have part (d : Nat) (hd : d<6) : u d + evenBit v d = v d ∧ u d % 2 = 1 := by
      have := hc d hd
      simp only [u,evenBit]
      omega
    have tw : total u + evens v = total v :=
      (totalAdd u (evenBit v)).symm.trans (agree _ _ (fun d hd=>(part d hd).1))
    have cu : capacity u := by
      intro d hd
      have := part d hd
      have := hc d hd
      have ee : evenBit v d ≤ evens v := atMostTotal (evenBit v) d hd
      omega
    obtain ⟨q,w,oq,mq,tq⟩ := reduceLarge u (fun d hd=>(part d hd).2) cu (by omega)
    have ww : weak q (counts a b) := by
      intro d hd
      change q d ≤ v d
      have := w d hd
      have := part d hd
      omega
    obtain ⟨p,hp,⟨c⟩⟩ := cover h a b q hh hf ww oq mq tq
    obtain ⟨fr,gl⟩ := transport c a b hf ww
    exact False.elim (Holes68.Far72.noPhysicalBoard p hp _ _ fr gl)
  · omega

def complementary (v z : Vector) := ∀d<6,v d+z d=85
theorem complementaryCounts (v z : Vector) (h : complementary v z) :
    evens v = odds z := by
  apply agree
  intro d hd
  have := h d hd
  simp only [evenBit]
  omega

theorem opposite (cover : PhysicalCover Holes68.Far72.cases) (caps : CapacityInput)
    (h : Nat) (a b : Mask) (hh : 52 ≤ heavy h) (hf : squareFree h a b)
    (x y : Mask) (hc : complementary (counts a b) (counts x y)) :
    total (counts a b) ≤ 244 + odds (counts x y) ∧
    ∃ d, d<6 ∧ 45 ≤ counts x y d := by
  have price := excessNeedsEven cover caps h a b hh hf
  rw [complementaryCounts _ _ hc] at price
  obtain ⟨d,hd,small⟩ := minAtMost40 cover h a b hh hf
  exact ⟨price,d,hd,by have := hc d hd;omega⟩

#print axioms minAtMost40
#print axioms excessNeedsEven
#print axioms opposite
end Odd72
