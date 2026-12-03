import Std

namespace Five69
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000

abbrev Pattern := Fin 32
abbrev Axis := Fin 5
def patterns := List.finRange 32
def dirs := List.finRange 5
def pairs : List (Axis × Axis) :=
  [(0,1),(0,2),(0,3),(0,4),(1,2),(1,3),(1,4),(2,3),(2,4),(3,4)]
def total (xs : List α) (f : α → Nat) := (xs.map f).sum
def bit (x : Pattern) (i : Axis) := (x.val.testBit i.val).toNat
def pair (x : Pattern) (ij : Axis × Axis) := bit x ij.1 * bit x ij.2
def weight (x : Pattern) := total dirs (bit x)
def countPairs (x : Pattern) := total pairs (pair x)
def bin (k : Nat) (x : Pattern) := if weight x=k then 1 else 0
def mass (m : Pattern → Nat) := total patterns m
def observe (m f : Pattern → Nat) := total patterns (fun x=> m x * f x)
def margin (m : Pattern → Nat) (i : Axis) := observe m (fun x=>bit x i)
def overlap (m : Pattern → Nat) (i j : Axis) := observe m (fun x=>pair x (i,j))

private theorem add (xs : List α) (a b : α → Nat) :
    total xs (fun x=>a x+b x)=total xs a+total xs b:=by
  induction xs with
  |nil => rfl
  |cons _ _ ih => simp only [total,List.map_cons,List.sum_cons] at *;omega
private theorem fixed (xs : List α) (v : Nat) :
    total xs (fun _=>v)=xs.length*v := by
  induction xs with
  |nil=>simp [total]
  |cons _ _ ih=>simp only [total,List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul] at *;omega
private theorem mul (xs : List α) (f : α → Nat) (v : Nat) :
    total xs (fun x=>v*f x)=v*total xs f:=by
  induction xs with
  |nil=>simp [total]
  |cons _ _ ih=>simp only [total,List.map_cons,List.sum_cons,Nat.mul_add] at *;omega
private theorem le (xs : List α) (a b : α → Nat) (h : ∀x∈xs,a x≤b x) :
    total xs a≤total xs b:=by
  induction xs with
  |nil=>exact Nat.le_refl _
  |cons x xs ih=>exact Nat.add_le_add (h x (by simp)) (ih fun y hy=>h y (by simp [hy]))

private theorem addObs (m a b : Pattern → Nat) :
    observe m (fun x=>a x+b x)=observe m a + observe m b := by
  unfold observe
  simp only [Nat.mul_add,add]
private theorem mulObs (m a : Pattern → Nat) (v : Nat) :
    observe m (fun x=>v*a x)=v*observe m a := by
  unfold observe
  have eq (x : Pattern) : m x*(v*a x)=v*(m x*a x) := by ac_rfl
  rw [funext eq,mul]
private theorem fixedObs (m : Pattern → Nat) (v : Nat) :
    observe m (fun _=>v)=v*mass m := by
  unfold observe mass
  have eq (x : Pattern) : m x*v=v*m x:=Nat.mul_comm _ _
  rw [funext eq,mul]
private theorem exchange (m : Pattern → Nat) (xs : List α) (f : Pattern → α → Nat) :
    observe m (fun x=>total xs (f x))=total xs (fun i=>observe m (fun x=> f x i)):=by
  induction xs with
  |nil=>simp [total,fixedObs]
  |cons i is ih=>
    change observe m (fun x=>f x i+total is (f x))=observe m (fun x=>f x i)+_
    rw [addObs,ih];rfl

private theorem balance (x : Pattern) :
    countPairs x + 5 + bin 3 x + bin 4 x = 3*weight x + 5*bin 0 x + 2*bin 1 x:=by
  decide +revert +kernel
private theorem remainder (x : Pattern) :
    weight x + 2*bin 0 x + bin 1 x = 2 + bin 3 x + 2*bin 4 x + 3*bin 5 x:=by
  decide +revert +kernel
private theorem binCap (m : Pattern → Nat) (cap : ∀x,m x≤4) (k : Nat) :
    observe m (bin k) ≤ 4*total patterns (bin k):=by
  have h:=le patterns (fun x=>m x*bin k x) (fun x=>4*bin k x)
    (fun x _=>Nat.mul_le_mul_right (bin k x) (cap x))
  rw [mul] at h
  exact h

/-- No multiplicities on the 32 labels meet all five margins and ten pair tests. -/
theorem impossible (m : Pattern → Nat) (cap : ∀x,m x≤4) (all : mass m=40)
    (five : ∀ i,margin m i=12)
    (ten : ∀ i j : Axis, i.val<j.val → 4≤overlap m i j) : False := by
  have w : observe m weight=60:=by
    unfold weight
    rw [exchange]
    change total dirs (margin m)=60
    rw [funext five,fixed];decide +kernel
  have p : 40≤observe m countPairs:=by
    unfold countPairs
    rw [exchange]
    have ord : ∀r∈pairs, r.1.val<r.2.val:=by decide +kernel
    have z:=le pairs (fun _=>4) (fun ij=>observe m (fun x=>pair x ij))
      (fun r hr=>ten r.1 r.2 (ord r hr))
    exact z
  have c0:=binCap m cap 0
  have c1:=binCap m cap 1
  rw [show total patterns (bin 0)=1 by decide +kernel] at c0
  rw [show total patterns (bin 1)=5 by decide +kernel] at c1
  have z:=congrArg (observe m) (funext balance)
  have b:=congrArg (observe m) (funext remainder)
  simp only [addObs,mulObs,fixedObs,all,w] at z b
  omega

#print axioms impossible
end Five69
