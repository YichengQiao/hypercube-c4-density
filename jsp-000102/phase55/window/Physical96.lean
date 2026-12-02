import Std

namespace Physical96

def word : Nat := 561842604632166095167151891405529990308124403735421622633
def eraseCoord (x i : Nat) : Nat := x % (2^i) + (x / 2^(i+1)) * 2^i
def present (w x i : Nat) : Bool := w.testBit (32*i + eraseCoord x i)

def edges : List (Nat × Nat) :=
  (List.range 6).flatMap fun i =>
    ((List.range 64).filter fun x => !(x.testBit i)).map fun x => (x,i)

def retained (w : Nat) : List (Nat × Nat) :=
  edges.filter fun e => present w e.1 e.2

def facetSize (w i : Nat) (s : Bool) : Nat :=
  ((retained w).filter fun e => e.2 != i && e.1.testBit i == s).length

def facetSizes (w : Nat) : List Nat :=
  (List.range 6).flatMap fun i => [facetSize w i false, facetSize w i true]

def squares : List (Nat × Nat × Nat) :=
  (List.range 6).flatMap fun i =>
    (List.range i).flatMap fun j =>
      ((List.range 64).filter fun x => !(x.testBit i) && !(x.testBit j)).map fun x => (x,i,j)

def fullSquare (w : Nat) (s : Nat × Nat × Nat) : Bool :=
  let x := s.1
  let i := s.2.1
  let j := s.2.2
  present w x i && present w (x + 2^j) i &&
  present w x j && present w (x + 2^i) j

set_option maxRecDepth 50000
set_option maxHeartbeats 4000000

theorem gridSize : edges.length = 192 ∧ squares.length = 240 := by decide
theorem edgeCount : (retained word).length = 96 := by decide
theorem clean : (squares.filter (fullSquare word)).length = 0 := by decide
theorem twelveFacets :
    facetSizes word = [40,40,40,40,40,40,40,40,40,40,40,40] := by decide

#print axioms gridSize
#print axioms edgeCount
#print axioms clean
#print axioms twelveFacets

end Physical96
