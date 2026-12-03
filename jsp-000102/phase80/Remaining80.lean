import Slice80

namespace Remaining80

-- m is the intersection of the small repair with the nine projected defects.
theorem copied (k n m:Nat) (small:k≤3) (symdiff:n+2*m=k+9) (lower:15≤k+n) :
    k=3 ∧ m=0 ∧ n=12 := by omega

-- Inputs for the last two holes in the list of feasible ordinary spectra.
theorem tail (a b c d:Nat) (minima:41≤a ∧ 42≤b)
    (sort:a≤b ∧ b≤c ∧ c≤d) (size:38+39+a+b+c+d=246)
    (q3:¬(a=41 ∧ b=42 ∧ c=42 ∧ d=44))
    (q5:¬(a=42 ∧ b=42 ∧ c=42 ∧ d=43)) :
    a=41 ∧ b=42 ∧ c=43 ∧ d=43 := by omega

-- a is the smaller horizontal defect count. All exclusions are premises.
theorem split (a b k:Nat)(size:a+b+9=53)(ordered:a≤b)(lo:12≤a)
    (even:a%2=0)(old:a≠14 ∧ a≠20 ∧ a≠22)(row:a≠16)
    (radius:a=12 → k≤3)(large:3<k)(limit:a=18 → k≤6) :
    a=18 ∧ b=26 ∧ (k=4 ∨ k=5 ∨ k=6) := by omega

#print axioms copied
#print axioms tail
#print axioms split
end Remaining80
