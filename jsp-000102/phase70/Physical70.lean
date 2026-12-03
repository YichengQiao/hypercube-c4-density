import Slots70
namespace Physical70
open Holes68 Charges70 Arms70 Slots70
set_option maxRecDepth 14000

def columnSlot (p : Board) (d i : Nat) : Slot :=
  let x := i % 2^d + i / 2^d * 2^(d+1)
  let y := x+2^d
  let far := (List.range 4).filter (fun j => p.goals[5+5*j+d]!.testBit i)
  let sides := far.map fun j => [join x j,join y j,edge d x (j%2)]
  let lows := (List.range d).filter (fun r => !x.testBit r)
  let inner := lows.flatMap fun r => (List.range 2).map fun z =>
    [edge d x z,edge d (x+2^r) z,edge r x z,edge r y z]
  Slot.edge (hole x) (hole y) (edge d x 0) (edge d x 1) (sides ++ inner)

def cells (p : Board) (b : Nat) : List Slot :=
  let sites := List.range 32
  if b=0 then sites.map (fun x => .one (hole x))
  else if b=1 then sites.map (fun x => .one (opposed (hole x)))
  else if b<7 then (List.range 16).map (columnSlot p (b-2))
  else
    let q := b-7
    sites.map fun x => .join (join x (2*q)) (join x (2*q+1)) (hole x) (p.holes.testBit (32*q+x))

def supply (b : Nat) := if b=0 then 4 else if b=1 then 28 else if b<7 then 20 else 44
def needed (p : Board) (b : Nat) := if b<2 then 0 else if b<7 then p.goals[b-2]! else 40

/-- The first two lists test the holes and their complement. Each column
    has 16 sites plus four holes. The two join lists have 32 sites plus
    four low holes and eight arm holes. Only actual bit counts occur here. -/
def counted (p : Board) (m : Bits) :=
  ∀ b < 9, (∀ s ∈ cells p b, clean m (squares s) = true) ∧
    sum (space m) (cells p b) ≤ supply b ∧ needed p b ≤ sum (used m) (cells p b)

def spec (p : Board) := physical p.holes p.goals
def patterns (p : Board) (b : Nat) := (cells p b).flatMap (blocked (limit (spec p) b))

def constraintsMatch (p : Board) : Bool :=
  let d := spec p
  d.buckets.size == 9 && d.bad.toList == (List.range 9).flatMap (patterns p) &&
  (List.range 9).all fun b =>
    let q := limit d b
    supply b == needed p b + q && (cells p b).all (small q) &&
    events d b == (cells p b).flatMap (units q)

theorem verified : Four70.cases.all constraintsMatch = true := by native_decide

theorem noCompletion (p : Board) (hp : p ∈ Four70.cases) (m : Bits) : ¬ counted p m := by
  intro real
  have chk := List.all_eq_true.mp verified p hp
  simp only [constraintsMatch,Bool.and_eq_true,beq_iff_eq] at chk
  have each (b : Nat) (h : b < 9) :
      clean m (patterns p b) = true ∧ count m (events (spec p) b) ≤ limit (spec p) b := by
    have e := List.all_eq_true.mp chk.2 b (List.mem_range.mpr h)
    simp only [Bool.and_eq_true,beq_iff_eq] at e
    obtain ⟨s,le,ge⟩ := real b h
    obtain ⟨good,eq⟩ := accounted m (cells p b) _ s e.1.2 (by omega)
    exact ⟨good,by rw [e.2]; omega⟩
  apply Wired70.noExtension p hp m
  change admissible (spec p) m
  constructor
  · intro z hz
    rw [chk.1.2] at hz
    obtain ⟨b,hb,hz⟩ := List.mem_flatMap.mp hz
    have e := List.all_eq_true.mp (each b (List.mem_range.mp hb)).1 z hz
    simpa using e
  · intro b
    by_cases h : b < 9
    · exact (each b h).2
    · have outside : (spec p).buckets.size ≤ b := by omega
      simp [events,Array.getElem?_eq_none outside,count]

#print axioms noCompletion
end Physical70
