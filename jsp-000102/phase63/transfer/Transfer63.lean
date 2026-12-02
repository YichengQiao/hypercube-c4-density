import Std

namespace Transfer63

set_option maxRecDepth 100000
set_option maxHeartbeats 12000000

abbrev Graph := Nat → Bool
abbrev Slot := Nat × Nat

/-- Address (8 times the lower endpoint, plus direction), heavy direction seven. -/
def copies (g : Graph) (s : Slot) : Nat :=
  (g (8*s.1+s.2)).toNat + (g (8*(s.1+128)+s.2)).toNat

def tot (xs : List α) (f : α → Nat) : Nat := (xs.map f).sum

theorem totalAdd (xs : List α) (f h : α → Nat) :
    tot xs (fun s => f s+h s) = tot xs f + tot xs h := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [tot,List.map_cons,List.sum_cons] at *; omega

theorem totalLe (xs : List α) (f h : α → Nat) (le : ∀ s ∈ xs,f s≤h s) :
    tot xs f ≤ tot xs h := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    have t:=ih (fun s hs=>le s (by simp [hs]))
    have u:=le x (by simp)
    simp only [tot,List.map_cons,List.sum_cons] at *; omega

theorem totalConst (xs : List α) (b : Nat) : tot xs (fun _ => b)=xs.length*b := by
  induction xs with
  | nil => simp [tot]
  | cons x xs ih =>
    simp only [tot,List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul] at *; omega

theorem totalMul (xs : List α) (w : Nat) (f : α → Nat) :
    tot xs (fun x=>w*f x)=w*tot xs f := by
  induction xs with
  | nil => simp [tot]
  | cons x xs ih =>
    simp only [tot,List.map_cons,List.sum_cons,Nat.mul_add] at *; omega

theorem totalSwap (xs : List α) (ys : List β) (f : α → β → Nat) :
    tot xs (fun x=>tot ys (f x)) = tot ys (fun y=>tot xs (fun x=>f x y)) := by
  induction xs with
  | nil => simpa [tot] using (totalConst ys 0).symm
  | cons x xs ih =>
    change tot ys (f x)+tot xs (fun a=>tot ys (f a)) =
      tot ys (fun y=>f x y+tot xs (fun a=>f a y))
    rw [totalAdd,ih]

def translate (u : Nat) (s : Slot) : Slot :=
  ((s.1 ^^^ u) &&& (127 ^^^ 2^s.2),s.2)

def orbitTotal (g : Graph) (group : List Nat) (s : Slot) :=
  tot group (fun t=>copies g (translate t s))

/-- Sum the actual inequalities in every translated face, using actual occupancies
    on both layers. There is no hypothesis that either horizontal layer is periodic. -/
theorem orbitPrice (g : Graph) (group : List Nat) (face : List Slot)
    (w : Slot → Nat) (b : Nat)
    (localBound : ∀ t ∈ group, tot face (fun s=>w s*copies g (translate t s))≤b) :
    tot face (fun s=>w s*orbitTotal g group s)≤group.length*b := by
  calc
    _ = tot face (fun s=>tot group (fun t=>w s*copies g (translate t s))) := by
      simp only [totalMul,orbitTotal]
    _ = tot group (fun t=>tot face (fun s=>w s*copies g (translate t s))) := totalSwap _ _ _
    _ ≤ tot group (fun _ => b) := totalLe _ _ _ localBound
    _ = _ := totalConst _ _

def directionSlots (k : Nat) : List Slot :=
  (((List.range 128).filter (fun x=> !x.testBit k)).map (fun x=>(x,k)))
def piece (r k : Nat) : List Slot :=
  ((List.range 32).filter (fun x=> !x.testBit k)).map (fun x=>(32*r+x,k))
def faceSlots (r : Nat) : List Slot := (List.range 5).flatMap (piece r)
private theorem sameSlots (k : Fin 5) :
    directionSlots k.val = (List.range 4).flatMap (fun r=>piece r k.val) := by
  decide +revert +kernel

private theorem sumAppend (xs ys : List Nat) : (xs++ys).sum=xs.sum+ys.sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp only [List.cons_append,List.sum_cons,ih];omega

theorem flatTotal (xs : List α) (ys : α → List β) (f : β → Nat) :
    tot (xs.flatMap ys) f=tot xs (fun x=>tot (ys x) f) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.flatMap_cons,tot,List.map_append,sumAppend,List.map_cons,List.sum_cons] at *; omega

theorem permTotal (xs ys : List α) (h : xs.Perm ys) (f : α → Nat) : tot xs f=tot ys f := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp only [tot,List.map_cons,List.sum_cons] at *; omega
  | swap x y xs => simp only [tot,List.map_cons,List.sum_cons];omega
  | trans _ _ ih ih' => exact ih.trans ih'

theorem physicalSplit (g : Graph) :
    tot (List.range 5) (fun k=>tot (directionSlots k) (copies g)) =
    tot (List.range 4) (fun r=>tot (faceSlots r) (copies g)) := by
  have aux (xs : List Nat) (hk : ∀k∈xs,k<5) :
      tot xs (fun k=>tot (directionSlots k) (copies g)) =
      tot xs (fun k=>tot (List.range 4) (fun r=>tot (piece r k) (copies g))) := by
    induction xs with
    | nil => rfl
    | cons k ks ih =>
      have hh:=sameSlots ⟨k,hk k (by simp)⟩
      change directionSlots k = _ at hh
      have t:=ih (fun a ha=>hk a (by simp [ha]))
      have head : tot (directionSlots k) (copies g) =
          tot (List.range 4) (fun r=>tot (piece r k) (copies g)) := by rw [hh,flatTotal]
      have addEq := congr (congrArg Nat.add head) t
      exact addEq
  rw [aux (List.range 5) (fun _ hk=>List.mem_range.mp hk),totalSwap]
  simp only [faceSlots,flatTotal]

/-- Five light directions of 85 require at least one of these four physical
    Q5-base, two-layer cells to contain at least 107 horizontal edges. -/
theorem requiredCell (g : Graph)
    (h : ∀k∈List.range 5, tot (directionSlots k) (copies g)=85) :
    ∃r∈List.range 4, 107≤tot (faceSlots r) (copies g) := by
  apply Classical.byContradiction
  intro neg
  have cap : ∀r∈List.range 4, tot (faceSlots r) (copies g)≤106 := by
    intro r hr
    have hn : ¬ 107≤tot (faceSlots r) (copies g) := fun u=>neg ⟨r,hr,u⟩
    omega
  have up:=totalLe _ _ _ cap
  have lo:=totalLe (List.range 5) (fun _=>85) _ (fun k hk=>Nat.le_of_eq (h k hk).symm)
  rw [totalConst,List.length_range] at lo up
  rw [physicalSplit] at lo
  omega

#print axioms orbitPrice
#print axioms physicalSplit
#print axioms requiredCell
end Transfer63
