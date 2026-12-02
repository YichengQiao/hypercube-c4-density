import Transfer63
import Lean
namespace Parallel63
open Transfer63

def axes (a : Nat) := (List.range 7).filter (fun k=>a.testBit k)
def bases (a : Nat) := (List.range 128).filter (fun x=>(x &&& a)==0)
def inside (a v : Nat) := (List.range 128).filter (fun x=>(x &&& (127 ^^^ a))==v)
def slots (a v : Nat) : List Slot :=
  (axes a).flatMap fun k=>((inside a v).filter (fun x=> !x.testBit k)).map (fun x=>(x,k))
def order (x y : Slot) : Bool := decide (8*x.1+x.2 ≤ 8*y.1+y.2)
def partitionTest (a : Nat) : Bool :=
  (((axes a).flatMap directionSlots).mergeSort order ==
   ((bases a).flatMap (slots a)).mergeSort order)
private theorem partitions : (List.range 128).all partitionTest = true := by native_decide

private theorem flat (xs : List α) (ys : α → List β) (f : β → Nat) :
    tot (xs.flatMap ys) f=tot xs (fun x=>tot (ys x) f) := Transfer63.flatTotal xs ys f

theorem physicalPartition (g : Graph) (a : Nat) (ha : a<128) :
    tot (axes a) (fun k=>tot (directionSlots k) (copies g)) =
    tot (bases a) (fun v=>tot (slots a v) (copies g)) := by
  rw [← flat,← flat]
  apply Transfer63.permTotal
  have check:=List.all_eq_true.mp partitions a (List.mem_range.mpr ha)
  have eq : ((axes a).flatMap directionSlots).mergeSort order =
      ((bases a).flatMap (slots a)).mergeSort order := beq_iff_eq.mp check
  have step:=(List.mergeSort_perm ((axes a).flatMap directionSlots) order).symm
  rw [eq] at step
  exact step.trans (List.mergeSort_perm _ _)

def numbers (s : String) : List (List Nat) :=
  ((s.splitOn "\n").filter (fun l=> !l.isEmpty)).map fun l=>(l.splitOn " ").map String.toNat!
def charts : List (Nat×Nat) := (numbers (include_str "charts.txt")).map fun l=>(l[0]!,l[1]!)
def table := ((numbers (include_str "caps.txt")).map List.toArray).toArray
def word (m : Nat) (vs : List Nat) : Nat :=
  vs.foldr (fun v z=>2*z+(m.testBit v).toNat) 0
def cap (d m : Nat) := (table[d-1]!)[m]!
def price (m a v : Nat) := cap (axes a).length (word m (inside a v))
def screened (z : Nat×Nat) :=
  z.2==0 || (decide (z.2<128) && decide (tot (bases z.2) (price z.1 z.2)<(axes z.2).length*85))

theorem catalogue : charts.all screened = true ∧
    (charts.filter (fun z=>z.2!=0)).length=2610 ∧ charts.length=2619 := by native_decide

/-- The table inequality on each physical cell is supplied by the separate two-layer
    capacity calculation. Within those hypotheses every one of the 2,610 charts fails. -/
theorem excluded (g : Graph) (z : Nat×Nat) (member : z∈charts) (marked : z.2≠0)
    (directions : ∀k∈axes z.2,tot (directionSlots k) (copies g)=85)
    (physicalCaps : ∀v∈bases z.2,tot (slots z.2 v) (copies g)≤price z.1 z.2 v) : False := by
  have t:=List.all_eq_true.mp catalogue.1 z member
  simp [screened,marked] at t
  have lo:=totalLe (axes z.2) (fun _=>85) _ (fun k hk=>Nat.le_of_eq (directions k hk).symm)
  rw [totalConst,physicalPartition g _ t.1] at lo
  have hi:=totalLe (bases z.2) _ _ physicalCaps
  omega

#print axioms catalogue
#print axioms physicalPartition
#print axioms excluded
end Parallel63
