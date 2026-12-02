import Full62

namespace Lift62

open Full62
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

def degree (b : Axis→Bool) := total axes fun i=>(b i).toNat
def localDegree (b : Axis→Bool) (p : Axis×Axis) :=
  total (axes.filter fun i=>i != p.1 && i != p.2) fun i=>(b i).toNat
def c3 : Nat→Nat |3=>1 |4=>4 |5=>10 |6=>20 |_=>0
def good (d : Nat) := 4*c3 d + 2*(decide (d=6)).toNat
def low (d : Nat) := (decide (d≤2)).toNat
def cell (l : List Nat) (p : Axis×Axis) (a b : Bool) : List Nat :=
  l.filter fun x=> (x.testBit p.1.val == a) && (x.testBit p.2.val == b)

/-- Precisely the one-sided Q6 star inequality on each coordinate six-face,
using the parity inherited from the ambient eight-cube. -/
def SixBound (g : Graph) (side : Bool) : Prop :=
  ∀ p∈pairs, ∀ a b : Bool,
    total (cell (shore side) p a b) (fun x=>good (localDegree (on g x) p)) ≤
    632+5*total (cell (shore side) p a b) (fun x=>low (localDegree (on g x) p))

private theorem cells (l : List Nat) (p : Axis×Axis) (f : Nat→Nat) :
    total (cell l p false false) f + total (cell l p false true) f +
    total (cell l p true false) f + total (cell l p true true) f = total l f := by
  induction l with
  |nil=>rfl
  |cons x t ih=>
    cases b : x.testBit p.1.val <;> cases c : x.testBit p.2.val <;>
      simp [cell,List.filter_cons,b,c,total] at ih ⊢ <;> omega

private def bits (x0 x1 x2 x3 x4 x5 x6 x7 : Bool) (i : Axis) :=
  [x0,x1,x2,x3,x4,x5,x6,x7][i.val]!
private def identity (b : Axis→Bool) : Prop :=
  2*cost (degree b)+402*degree b+5*total pairs (fun p=>low (localDegree b p)) =
  1610+total pairs (fun p=>good (localDegree b p))
private instance (b : Axis→Bool) : Decidable (identity b) := inferInstanceAs (Decidable (_=_))
private theorem table (x0 x1 x2 x3 x4 x5 x6 x7 : Bool) :
    identity (bits x0 x1 x2 x3 x4 x5 x6 x7) := by decide +revert +kernel

theorem chargeIdentity (b : Axis→Bool) : identity b := by
  have all (i : Axis) : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 := by decide +revert +kernel
  have eq : b=bits (b 0) (b 1) (b 2) (b 3) (b 4) (b 5) (b 6) (b 7) := by
    funext i
    rcases all i with h|h|h|h|h|h|h|h <;> subst i <;> rfl
  exact eq ▸ table _ _ _ _ _ _ _ _

private theorem shoreLen (b : Bool) : (shore b).length=128 := by decide +revert +kernel

theorem budget_of_six (g : Graph) (b : Bool) (degSum : total (shore b) (deg g)=683)
    (bounds : SixBound g b) : budget g b := by
  let A (x : Nat) (p : Axis×Axis) :=good (localDegree (on g x) p)
  let L (x : Nat) (p : Axis×Axis) :=low (localDegree (on g x) p)
  have z (p : Axis×Axis) (hp : p∈pairs) :
      total (shore b) (fun x=>A x p) ≤ 2528+5*total (shore b) (fun x=>L x p) := by
    have e:=cells (shore b) p (fun x=>A x p)
    have f:=cells (shore b) p (fun x=>L x p)
    have h0:=bounds p hp false false;have h1:=bounds p hp false true
    have h2:=bounds p hp true false;have h3:=bounds p hp true true
    dsimp only [A,L] at *;omega
  have cap:=totalLe pairs _ _ z
  rw [add,scale,const,swapTotals,swapTotals pairs (shore b)] at cap
  have tab:=totalCong (shore b)
    (fun x=>2*cost (deg g x)+402*deg g x+5*total pairs (L x))
    (fun x=>1610+total pairs (A x)) (fun x _=>chargeIdentity (on g x))
  rw [add,add,add,scale,scale,scale,const,degSum] at tab
  have np : pairs.length=28 := by decide
  rw [np] at cap
  rw [shoreLen] at tab
  let lo := total (shore b) (fun x=>total pairs (L x))
  let hi := total (shore b) (fun x=>total pairs (A x))
  change hi ≤ 28*2528 + 5*lo at cap
  change 2*total (shore b) (fun x=>cost (deg g x))+402*683+5*lo=128*1610+hi at tab
  unfold budget
  omega

/-- Each chosen edge has exactly one endpoint on each parity side. -/
theorem equal_degree_sums (g : Graph) (b : Bool) :
    total (shore b) (deg g)=total (shore (!b)) (deg g) := by
  unfold deg
  rw [swapTotals,swapTotals (shore (!b))]
  apply totalCong;intro i _
  have h:=Full62.along (fun x=>(on g x i).toNat) b i
  simpa only [Full62.same] using h

/-- Counting degree at the even endpoints counts each physical edge once. -/
theorem atMostThree (g : Graph) (sq : free g) (edgeCount : total (shore false) (deg g)=683)
    (six : ∀ b,SixBound g b) :
    fullCount g false+fullCount g true≤3 ∧
    (fullCount g false+fullCount g true=3 → fullPairs g false=0) := by
  apply Full62.atMostThree g sq
  intro b;apply budget_of_six g b _ (six b)
  cases b with
  |false=>exact edgeCount
  |true=>rw [equal_degree_sums g true];exact edgeCount
#print axioms chargeIdentity
#print axioms budget_of_six
#print axioms atMostThree
end Lift62
