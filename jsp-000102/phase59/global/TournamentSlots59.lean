import Triangle59

namespace Tournament59
open Triangle59
set_option maxRecDepth 10000
set_option maxHeartbeats 800000

abbrev Tour := P → Bool
def tail (p : P) (forward : Bool) := if forward then p.1 else p.2
def head (p : P) (forward : Bool) := if forward then p.2 else p.1
def cut (x : V → Bool) (p : P) (forward : Bool) :=
  (x (tail p forward) && !(x (head p forward))).toNat
def score (t : Tour) (x : V → Bool) := total pairs fun p => cut x p (t p)
def outdegree (t : Tour) (v : V) := total pairs fun p => (tail p (t p) == v).toNat
def reverse (t : Tour) (p : P) := !(t p)
def away (v : V) (p : P) := ((p.1 != v) && (p.2 != v)).toNat
def triples : List Nat :=
  [7,11,13,14,19,21,22,25,26,28,35,37,38,41,42,44,49,50,52,56,
   67,69,70,73,74,76,81,82,84,88,97,98,100,104,112]
def through (v : V) := triples.filter (fun s => s.testBit v.val)
def takeSide (s : Nat) (v : V) := s.testBit v.val
theorem num : ∀ v : V, (through v).length=15 := by decide
theorem nonincident : ∀ v : V, total pairs (away v)=15 := by decide
theorem edgeTerm : ∀ (v i j : V) (f : Bool), i≠j →
    total (through v) (fun s => cut (takeSide s) (i,j) f) =
    10*(tail (i,j) f == v).toNat + 4*away v (i,j) := by decide

end Tournament59
