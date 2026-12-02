import Std

namespace Rank61

/-- With two colored six-coordinate downsets, remove their two roots and
    twelve singletons. Each of the fifteen coordinate pairs is present.
    Four colored four-sets force at least eight colored triples. -/
theorem twoLayerIncidence (p t f : Nat) (levels : p+t+f=26)
    (pairs : 15≤p) (shadow : 4≤f → 8≤t) :
    p+3*t+6*f < 60 := by omega

/-- A family of k labeled objects of size four in a six-element set is
    represented by its mask of four-set indices. This small lemma checks
    that any three distinct four-sets cover at least nine distinct triples. -/
def four : List Nat := [15,23,27,29,30,39,43,45,46,51,53,54,57,58,60]
def three : List Nat := [7,11,13,14,19,21,22,25,26,28,35,37,38,41,42,44,49,50,52,56]
def wt (n : Nat) := ((List.range 6).filter (fun d=>n.testBit d)).length
theorem masks : ((List.range 64).filter (fun x=>wt x==4))=four ∧
    ((List.range 64).filter (fun x=>wt x==3))=three := by decide
def triples (x y z : Nat) : Nat := (three.filter fun t=>
  (t&&&x)==t || (t&&&y)==t || (t&&&z)==t).length

theorem threeCover : ∀x∈four,∀ y∈four,∀ z∈four,x<y → y<z → 9≤triples x y z := by decide

#print axioms twoLayerIncidence
#print axioms threeCover
end Rank61
