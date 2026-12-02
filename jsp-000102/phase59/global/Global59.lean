import DenseTriangle59
import Tournament59

namespace Global59
open Triangle59
set_option maxHeartbeats 600000
set_option maxRecDepth 10000

private def swap (i j k : V) := if k=i then j else if k=j then i else k
private def chart (i j k : V) := swap 1 i (swap 2 j k)
private def inv (i j k : V) := swap 2 j (swap 1 i k)
private def sortPair (i j : V) : P := if i<j then (i,j) else (j,i)
private def pairMap (i j : V) (p : P) := sortPair (chart i j p.1) (chart i j p.2)
private theorem tab : ∀ i j : V, 0<i → i<j →
    chart i j 0=0 ∧ chart i j 1=i ∧ chart i j 2=j ∧
    (∀k,inv i j (chart i j k)=k) ∧ (pairs.map (pairMap i j)).Perm pairs := by decide
private theorem sortedHit (m : Marks) (x : V→Bool) (i j : V) :
    hit m x (sortPair i j) = hit m x (i,j) := by
  unfold sortPair
  split
  · rfl
  · simp [hit,Bool.and_comm]
private theorem eqSum (l : List α) (f g : α→Nat) (h : ∀ x∈l,f x=g x) :
    total l f=total l g := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    change f a+total l f=g a+total l g
    rw [h a (by simp),ih fun b hb => h b (by simp [hb])]
private theorem leSum (l : List α) (f g : α→Nat) (h : ∀ x∈l,f x≤g x) :
    total l f≤total l g := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons a l ih => exact Nat.add_le_add (h a (by simp)) (ih fun b hb => h b (by simp [hb]))
private theorem permSum {l r : List α} (p : l.Perm r) (f : α→Nat) : total l f=total r f := by
  induction p with
  | nil => rfl
  | cons a _ ih => exact congrArg (f a + ·) ih
  | swap a b l => change f b+(f a+total l f)=f a+(f b+total l f);omega
  | trans _ _ a b => exact a.trans b

def flat (m : Marks) := ∀ i j : V, 0<i → i<j →
  xor (diff m 0 i) (diff m 0 j)≠diff m i j
theorem trianglesNegative (m : Marks) (sm : ∀x,score m x≤6) : flat m := by
  intro i j hi hj h
  obtain ⟨z,o,t,invOK,permOK⟩:=tab i j hi hj
  let mm : Marks := fun a b => m (chart i j a) (chart i j b)
  have pos : positive mm := by simpa only [positive,diff,mm,z,o,t] using h
  obtain ⟨x,hx⟩:=positiveTriangle mm pos
  let xx : V→Bool := fun k => x (inv i j k)
  have eq : score mm x=score m xx := by
    calc
      _ = total pairs (fun p => hit m xx (pairMap i j p)) := by
        apply eqSum
        intro p _
        unfold pairMap
        rw [sortedHit]
        simp only [hit,xx,mm,invOK]
      _ = total (pairs.map (pairMap i j)) (hit m xx) := by simp only [total,List.map_map];rfl
      _ = _ := permSum permOK _
  have hxx:=sm xx
  omega

def gauge (m : Marks) (i : V) := if i=0 then false else !(diff m 0 i)
def norm (m : Marks) (i j : V) := xor (m i j) (gauge m i)
def tournament (m : Marks) : Tournament59.Tour := fun p => norm m p.1 p.2
private theorem pivot : ∀ a b : Bool, xor b (!(xor a b)) = !(xor a false) := by decide
private theorem corner : ∀ a b c d e f : Bool,
    xor (xor a b) (xor c d) ≠ xor e f →
    xor f (!(xor c d)) = !(xor e (!(xor a b))) := by decide
theorem normalizedOpposite (m : Marks) (neg : flat m) :
    ∀ p∈pairs,norm m p.2 p.1 = !(norm m p.1 p.2) := by
  intro p hp
  obtain ⟨i,j⟩:=p
  have lt := (allPairs.2 i j).mp hp
  have ltval : i.val<j.val := lt
  have jn : j≠0 := by intro hz;subst j;change i.val<0 at ltval;omega
  by_cases iz:i=0
  · subst i
    simp only [norm,gauge,jn,if_false,if_true,diff]
    exact pivot _ _
  · have ip : 0<i := by
      have nzero : i.val≠0 := fun h => iz (Fin.ext h)
      change 0<i.val
      omega
    have n:=neg i j ip lt
    simp only [norm,gauge,jn,iz,if_false,diff]
    exact corner (m 0 i) (m i 0) (m 0 j) (m j 0) (m i j) (m j i) n
private theorem switchBit : ∀ a b c : Bool, (a == xor b c) = ((xor a c) == b) := by decide
theorem switchingScore (m : Marks) (x : V→Bool) :
    score (norm m) x=score m (fun i=>xor (x i) (gauge m i)) := by
  apply eqSum
  intro p _
  simp only [hit,norm,switchBit]
theorem regular (m : Marks) (sm : ∀x,score m x≤6) (v : V) :
    Tournament59.outdegree (tournament m) v=3 := by
  apply Tournament59.regularOfCuts
  intro x
  have e:=Tournament59.markScore (norm m) (normalizedOpposite m (trianglesNegative m sm)) x
  change Tournament59.score (fun p=>norm m p.1 p.2) x≤6
  rw [←e,switchingScore]
  exact sm _

open DenseTriangle59
theorem markedBound (g : Nat→Bool) (m : Marks) (hm : goodMarks g m) (x : V→Bool) :
    score m x≤total pairs (denseAt g (lower x)) := by
  apply leSum
  intro p hp
  unfold denseAt hit
  rw [lower_bit,lower_bit]
  by_cases h:x p.1=m p.1 p.2
  · by_cases k:x p.2=m p.2 p.1
    · simp [h,k,hm p hp]
    · rw [beq_false_of_ne k];simp
  · rw [beq_false_of_ne h];simp

/-- Every coherent choice of dense quadrants normalizes to a regular tournament
    when every heavy-direction edge position belongs to at most six dense cells. -/
theorem physicalRegular (g : Nat→Bool) (m : Marks) (hm : goodMarks g m)
    (small : ∀ v : Nat, v<128 → total pairs (denseAt g v)≤6) :
    (∀p∈pairs,norm m p.2 p.1 = !(norm m p.1 p.2)) ∧
    ∀i,Tournament59.outdegree (tournament m) i=3 := by
  have sm (x : V→Bool) := Nat.le_trans (markedBound g m hm x) (small (lower x) (lower_lt x))
  exact ⟨normalizedOpposite _ (trianglesNegative _ sm),regular _ sm⟩

#print axioms trianglesNegative
#print axioms regular
#print axioms physicalRegular
end Global59
