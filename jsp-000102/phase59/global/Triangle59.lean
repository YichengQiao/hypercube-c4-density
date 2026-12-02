import Std

namespace Triangle59
set_option maxRecDepth 10000
set_option maxHeartbeats 500000

abbrev V := Fin 7
abbrev P := V × V
abbrev Marks := V → V → Bool
def pairs : List P :=
  [(0,1),(0,2),(1,2),(3,4),(5,6),
   (0,3),(0,4),(0,5),(0,6),(1,3),(1,4),(1,5),(1,6),(2,3),(2,4),(2,5),(2,6),
   (3,5),(3,6),(4,5),(4,6)]

theorem allPairs : pairs.Nodup ∧ ∀ i j : V, ((i,j)∈pairs ↔ i<j) := by decide
def total (l : List α) (f : α → Nat) := (l.map f).sum
def hit (a : Marks) (x : V → Bool) (p : P) :=
  ((x p.1 == a p.1 p.2) && (x p.2 == a p.2 p.1)).toNat
def score (a : Marks) (x : V → Bool) := total pairs (hit a x)
def diff (a : Marks) (i j : V) := xor (a i j) (a j i)
def positive (a : Marks) := xor (diff a 0 1) (diff a 0 2) = diff a 1 2

private def flips : List (Fin 8) := [0,1,2,3,4,5,6,7]
private def block (i : V) : Fin 3 := if i.val<3 then 0 else if i.val<5 then 1 else 2
private def phase (a : Marks) (i : V) : Bool :=
  if i=1 then diff a 0 1 else if i=2 then diff a 0 2 else
  if i=4 then diff a 3 4 else if i=6 then diff a 5 6 else false
private def flip (s : Fin 8) (b : Fin 3) : Bool := s.val.testBit b.val
private def sample (a : Marks) (s : Fin 8) (i : V) := xor (phase a i) (flip s (block i))
private def wanted (a : Marks) (i j : V) := xor (phase a i) (a i j)

private theorem onePair : ∀ (i j : Fin 3) (a b c d : Bool),
    total flips (fun s => (((xor a (flip s i)) == c) && ((xor b (flip s j)) == d)).toNat) =
      if i=j then (if xor a c=xor b d then 4 else 0) else 2 := by decide

private def wt (a : Marks) (p : P) : Nat :=
  if block p.1=block p.2 then (if wanted a p.1 p.2=wanted a p.2 p.1 then 4 else 0) else 2
private theorem weight (a : Marks) (p : P) :
    total flips (fun s => hit a (sample a s) p) = wt a p :=
  onePair _ _ _ _ _ _

private theorem addSum (l : List α) (f g : α → Nat) :
    total l (fun x => f x+g x) = total l f + total l g := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [total,List.map_cons,List.sum_cons] at ih ⊢;omega
private theorem zeroSum (l : List α) : total l (fun _ => 0) = 0 := by
  induction l with
  | nil => rfl
  | cons a l ih => simpa [total] using ih
private theorem swapSum (l : List α) (m : List β) (f : α → β → Nat) :
    total l (fun x => total m (f x)) = total m (fun y => total l (fun x => f x y)) := by
  induction m with
  | nil => exact zeroSum l
  | cons b m ih =>
    change total l (fun x => f x b + total m (f x)) = _ + _
    rw [addSum, ih]
    rfl
private theorem simplifyStar : ∀ a b : Bool, xor false a=xor (xor a b) b := by decide
private theorem simplifyTriangle : ∀ a b c d e f : Bool,
    xor (xor a b) (xor c d)=xor e f → xor (xor a b) e=xor (xor c d) f := by decide

private theorem weightSum (a : Marks) (h : positive a) : total pairs (wt a)=52 := by
  have e01 : wanted a 0 1=wanted a 1 0 := simplifyStar (a 0 1) (a 1 0)
  have e02 : wanted a 0 2=wanted a 2 0 := simplifyStar (a 0 2) (a 2 0)
  have e12 : wanted a 1 2=wanted a 2 1 := simplifyTriangle (a 0 1) (a 1 0) (a 0 2) (a 2 0) _ _ h
  have e34 : wanted a 3 4=wanted a 4 3 := simplifyStar (a 3 4) (a 4 3)
  have e56 : wanted a 5 6=wanted a 6 5 := simplifyStar (a 5 6) (a 6 5)
  have b0 : block 0=0 := rfl
  have b1 : block 1=0 := rfl
  have b2 : block 2=0 := rfl
  have b3 : block 3=1 := rfl
  have b4 : block 4=1 := rfl
  have b5 : block 5=2 := rfl
  have b6 : block 6=2 := rfl
  have n01 : (0:Fin 3) ≠ 1 := by decide
  have n02 : (0:Fin 3) ≠ 2 := by decide
  have n12 : (1:Fin 3) ≠ 2 := by decide
  simp [total,pairs,wt,b0,b1,b2,b3,b4,b5,b6,n01,n02,n12,e01,e02,e12,e34,e56]

private theorem mono (l : List α) (f : α → Nat) (h : ∀ x, f x ≤ 6) :
    total l f ≤ 6*l.length := by
  induction l with
  | nil => simp [total]
  | cons a l ih =>
    have b:=h a
    simp only [total,List.map_cons,List.sum_cons,List.length_cons] at ih ⊢
    omega

/-- For arbitrary prescribed endpoint bits on all 21 pairs of seven coordinates,
    a positive triangle forces seven simultaneous marks at one actual assignment. -/
theorem positiveTriangle (a : Marks) (h : positive a) : ∃ x : V → Bool, 7≤score a x := by
  have w : total flips (fun s => score a (sample a s))=52 := by
    change total flips (fun s => total pairs (hit a (sample a s)))=52
    rw [swapSum]
    have ew : (fun p => total flips (fun s => hit a (sample a s) p))=wt a :=
      funext (weight a)
    rw [ew,weightSum a h]
  apply Classical.byContradiction
  intro no
  have small : ∀ s, score a (sample a s) ≤ 6 := by
    intro s
    by_cases b : 7 ≤ score a (sample a s)
    · exact False.elim (no ⟨sample a s,b⟩)
    · omega
  have n:=mono flips _ small
  rw [w] at n
  change 52 ≤ 48 at n
  omega

#print axioms allPairs
#print axioms positiveTriangle
end Triangle59
