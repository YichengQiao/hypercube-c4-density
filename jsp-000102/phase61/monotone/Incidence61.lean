import Std

namespace Incidence61
abbrev V := Fin 128
abbrev Ax := Fin 7
abbrev Pair := Ax × Ax
def pts : List V := List.finRange 128
def axes : List Ax := [0,1,2,3,4,5,6]
def pairs : List Pair := [(0,1),(0,2),(0,3),(0,4),(0,5),(0,6),
    (1,2),(1,3),(1,4),(1,5),(1,6),(2,3),(2,4),(2,5),(2,6),
    (3,4),(3,5),(3,6),(4,5),(4,6),(5,6)]
def rank (v : V) := ((List.finRange 7).filter (fun i => v.val.testBit i.val)).length
abbrev sub (x y : V) := x.val &&& y.val = x.val
def inCell (v : V) (p : Pair) (b : Bool) :=
  (v.val.testBit p.1.val == b) && (v.val.testBit p.2.val == b)
def price (r : Nat) : Int := ([21,15,6,-3,-9,-9,0,21] : List Int)[r]?.getD 0
def total (l : List α) (f : α → Int) : Int := (l.map f).sum

theorem congrTotal (l : List α) (f g : α→Int) (hc : ∀x∈l,f x=g x) : total l f=total l g := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [total,List.map_cons,List.sum_cons]
    rw [hc a (by simp),show (l.map f).sum=(l.map g).sum from ih (fun x hx=>hc x (by simp [hx]))]

theorem addTotal (l : List α) (f g : α→Int) :
    total l (fun x=>f x+g x)=total l f+total l g := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [total,List.map_cons,List.sum_cons] at ih ⊢;omega

theorem zeroTotal (l : List α) : total l (fun _ => 0)=0 := by
  induction l with
  | nil => rfl
  | cons a l ih => simpa [total] using ih

theorem swap (l : List α) (m : List β) (f : α→β→Int) :
    total l (fun x=>total m (f x))=total m (fun y=>total l (fun x=>f x y)) := by
  induction l with
  | nil => exact (zeroTotal m).symm
  | cons a l ih =>
    change total m (f a) + total l (fun x=>total m (f x)) = total m (fun y=>f a y+total l (fun x=>f x y))
    rw [addTotal,ih]

theorem leTotal (l : List α) (f g : α→Int) (hle : ∀x∈l,f x≤g x) : total l f≤total l g := by
  induction l with
  | nil => exact Int.le_refl 0
  | cons a l ih =>
    have h := hle a (by simp)
    have t := ih (fun x hx => hle x (by simp [hx]))
    simp only [total,List.map_cons,List.sum_cons] at t ⊢
    omega

def cost (p : Pair) (v : V) : Int :=
  (inCell v p false).toNat + ((rank v : Int)-6)*(inCell v p true).toNat
def faceCost (missing : V→Bool) (p : Pair) :=
  total pts (fun v => if missing v then cost p v else 0)
def rankCost (missing : V→Bool) :=
  total pts (fun v => if missing v then price (rank v) else 0)

theorem price_table : ∀v : V,total pairs (fun p => cost p v)=price (rank v) := by decide +kernel
theorem price_identity (m : V→Bool) : total pairs (faceCost m)=rankCost m := by
  unfold faceCost rankCost
  rw [swap]
  apply congrTotal
  intro v _
  cases h : m v
  · simp only [Bool.false_eq_true, ↓reduceIte];exact zeroTotal pairs
  · simp only [↓reduceIte];exact price_table v

theorem sumNormals (g : Int) (d : Ax→Int) :
    total pairs (fun p => g-d p.1-d p.2)=21*g-6*total axes d := by
  simp [total,pairs,axes]
  omega

theorem normalized_bound (m : V→Bool) (g h : Int) (d : Ax→Int)
    (hd : total axes d+h=g)
    (hc : ∀p∈pairs, (g-d p.1-d p.2)+faceCost m p≤520) :
    15*g+6*h+rankCost m≤10920 := by
  have z := leTotal pairs _ (fun _ => 520) hc
  rw [addTotal,sumNormals,price_identity] at z
  have t : total pairs (fun _ => 520)=10920 := by decide
  rw [t] at z
  omega

def pairSupport (p : Pair) : V := ⟨(2^p.1.val ||| 2^p.2.val)%128,Nat.mod_lt _ (by decide)⟩
theorem low_in_pair : ∀x : V,rank x≤2 → ∃p∈pairs, sub x (pairSupport p) := by decide +kernel
theorem contains_support : ∀x : V,∀i j : Ax,inCell x (i,j) true=true → sub (pairSupport (i,j)) x := by decide +kernel
theorem sub_trans {a b c : V} (h : sub a b) (k : sub b c) : sub a c := by
  change a.val &&& b.val=a.val at h
  change b.val &&& c.val=b.val at k
  change a.val &&& c.val=a.val
  calc
    a.val &&& c.val = (a.val &&& b.val) &&& c.val := by rw [h]
    _ = a.val &&& (b.val &&& c.val) := Nat.and_assoc ..
    _ = a.val := by rw [k,h]

theorem low_filled (m : V→Bool) (ideal : ∀ x y,sub x y → m y=true → m x=true)
    (hits : ∀p∈pairs,∃v : V,inCell v p true=true ∧ m v=true) :
    ∀x : V,rank x≤2 → m x=true := by
  intro x hx
  obtain ⟨p,hp,hsub⟩ := low_in_pair x hx
  obtain ⟨v,hv,hm⟩ := hits p hp
  exact ideal x v (sub_trans hsub (contains_support v p.1 p.2 hv)) hm

#print axioms normalized_bound
#print axioms low_filled
end Incidence61

