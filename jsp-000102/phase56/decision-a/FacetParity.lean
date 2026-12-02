import Std

namespace TypeAFacetParity

/-- The four physical edge entries are bits. The flag marks an even square. -/
def evenFace (a b c d : Bool) : Bool :=
  !(xor (xor a b) (xor c d))

theorem one_square (a b c d : Bool) :
    xor (evenFace a b c d) (xor (xor a b) (xor c d)) = true := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

/-- Compare the XOR of even-square flags with the XOR of the four physical
    edge bits in every row of any list. The only correction is the row count. -/
def parity : List Bool → Bool
  | [] => false
  | x :: xs => xor x (parity xs)

structure Row where
  a : Bool
  b : Bool
  c : Bool
  d : Bool

def marked (q : Row) : Bool := evenFace q.a q.b q.c q.d
def firstPair (q : Row) : Bool := xor q.a q.b
def secondPair (q : Row) : Bool := xor q.c q.d

theorem xor_step (a b x y t : Bool) :
    xor (!(xor a b)) (xor t (xor x y)) =
      xor (!t) (xor (xor a x) (xor b y)) := by
  cases a <;> cases b <;> cases x <;> cases y <;> cases t <;> decide

def oddLength : List Row → Bool
  | [] => false
  | _ :: xs => !(oddLength xs)

theorem grouped (qs : List Row) :
    parity (qs.map marked) =
      xor (oddLength qs) (xor (parity (qs.map firstPair)) (parity (qs.map secondPair))) := by
  induction qs with
  | nil => decide
  | cons q qs ih =>
    simp only [List.map_cons,parity,oddLength,marked,evenFace,firstPair,secondPair] at *
    rw [ih]
    exact xor_step _ _ _ _ _

theorem even_group (qs : List Row) (even : oddLength qs = false) :
    parity (qs.map marked) =
      xor (parity (qs.map firstPair)) (parity (qs.map secondPair)) := by
  rw [grouped,even]
  cases parity (qs.map firstPair) <;> cases parity (qs.map secondPair) <;> decide

#print axioms one_square
#print axioms grouped
#print axioms even_group

end TypeAFacetParity
