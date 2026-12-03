import Normalize66
namespace Relabel67
open Full62 Normalize66
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

/-- List order goes from canonical coordinates back to the source coordinates. -/
def pivots (h i : Axis) : List Axis :=
  let j := axis h i
  if j = 6 then [h] else [6,j,6,h]
def applyPivots : List Axis → Graph → Graph
  | [],g => g
  | p::ps,g => graph (applyPivots ps g) p
def sourceVertex : List Axis → Nat → Nat
  | [], x => x
  | p::ps,x => sourceVertex ps (vertexSwap p x)
def sourceAxis : List Axis → Axis → Axis
  | [], a => a
  | p::ps,a => sourceAxis ps (axis p a)
def normalize (g : Graph) (h i : Axis) : Graph := applyPivots (pivots h i) g

private theorem inside (h : Axis) (x : Fin 256) : vertexSwap h x.val < 256 := by
  native_decide +revert
theorem pull (g : Graph) (ps : List Axis) (x : Nat) (hx : x<256) (a : Axis) :
    on (applyPivots ps g) x a = on g (sourceVertex ps x) (sourceAxis ps a) := by
  induction ps generalizing x a with
  | nil => rfl
  | cons p ps ih =>
    exact (edge (applyPivots ps g) p x hx a).trans (ih _ (inside p ⟨x,hx⟩) _)

private theorem allSquare (g : Graph) (q : free g) (ps : List Axis) : free (applyPivots ps g) := by
  induction ps with
  | nil => exact q
  | cons _ _ h => exact Normalize66.squares _ _ h
theorem squares (g : Graph) (h i : Axis) (sq : free g) : free (normalize g h i) :=
  allSquare g sq _

theorem counts (g : Graph) (ps : List Axis) (a : Axis) :
    Physical66.direction (applyPivots ps g) a = Physical66.direction g (sourceAxis ps a) := by
  induction ps generalizing a with
  | nil => rfl
  | cons p ps ih => exact (Normalize66.counts _ p a).trans (ih _)

theorem heavyAxis (h i : Axis) (ne : i≠h) : sourceAxis (pivots h i) 7 = h := by
  decide +revert +kernel
theorem chosenAxis (h i : Axis) (ne : i≠h) : sourceAxis (pivots h i) 6 = i := by
  decide +revert +kernel
def horizontal (k : Fin 6) : Axis := ⟨k.val,by omega⟩
theorem otherAxis (h i : Axis) (ne : i≠h) (k : Fin 6) : sourceAxis (pivots h i) (horizontal k) ≠ h := by
  decide +revert +kernel
theorem lights (g : Graph) (h i : Axis) (ne : i≠h)
    (ls : ∀k : Axis,k≠h → Physical66.direction g k=85) (k : Fin 6) :
    Physical66.direction (normalize g h i) (horizontal k) = 85 :=
  (counts g _ _).trans (ls _ (otherAxis h i ne k))

def addresses (h i : Axis) (s : Bool) : List Nat :=
  (List.range 256).filter (fun x=>!x.testBit h.val && (x.testBit i.val == s))
def halfAddress (s : Bool) (x : Fin 64) : Nat := x.val + 64*s.toNat
def holeCount (g : Graph) (h i : Axis) (s : Bool) : Nat :=
  ((addresses h i s).filter (fun x=>!(on g x h))).length

/-- Reindex all sixty-four canonical heavy slots by their original lower endpoints. -/
theorem addressesPerm (h i : Axis) (ne : i≠h) (s : Bool) :
   ((List.finRange 64).map (fun x=>sourceVertex (pivots h i) (halfAddress s x))).Perm (addresses h i s) := by
  native_decide +revert
private theorem halfBound (s : Bool) (x : Fin 64) : halfAddress s x<256 := by
  cases s <;> simp [halfAddress] <;> omega

theorem addressEdge (g : Graph) (h i : Axis) (ne : i≠h) (s : Bool) (x : Fin 64) :
    on (normalize g h i) (halfAddress s x) 7 = on g (sourceVertex (pivots h i) (halfAddress s x)) h := by
  change on (applyPivots _ g) _ _ = _
  rw [pull g _ _ (halfBound s x), heavyAxis _ _ ne]

private theorem countMap (xs : List α) (f : α→β) (p : β→Bool) :
    (xs.filter (fun x=>p (f x))).length = ((xs.map f).filter p).length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases e : p (f x) <;> simp [e,ih]

theorem holes (g : Graph) (h i : Axis) (ne : i≠h) (s : Bool) :
    ((List.finRange 64).filter (fun x=>!(on (normalize g h i) (halfAddress s x) 7))).length = holeCount g h i s := by
  simp only [addressEdge g h i ne]
  exact (countMap (List.finRange 64) (fun x=>sourceVertex (pivots h i) (halfAddress s x))
    (fun v=>!(on g v h))).trans (((addressesPerm h i ne s).filter (fun v=>!(on g v h))).length_eq)

#print axioms squares
#print axioms lights
#print axioms addressEdge
#print axioms addressesPerm
#print axioms holes
end Relabel67

