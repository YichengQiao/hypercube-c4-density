import Incidence61
import Capacity61
import MonoRank61

namespace PhysicalPrice61
open Incidence61
abbrev Graph := Capacity61.Graph

def missing (g : Graph) (v : V) := !(Capacity61.vertical g v.val)
private theorem fin_range : pts.map Fin.val = List.range 128 := by decide +kernel
private theorem ranks : ∀v : V,rank v=Capacity61.rank7 v.val := by decide +kernel
private theorem prices : ∀v : V,price (rank v)=MonoRank61.f (MonoRank61.r v) := by decide +kernel

private theorem filterNat (xs : List V) (b : Nat→Bool) (f : Nat→Nat) :
    (Capacity61.total ((xs.map Fin.val).filter b) f : Int) =
    total xs (fun x => if b x.val then (f x.val : Int) else 0) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases h : b x.val <;>
      simp [Capacity61.total,total,h,List.filter] at ih ⊢ <;> omega

private theorem mulTotal (xs : List V) (f : V→Int) (k : Int) :
    total xs (fun x => k*f x)=k*total xs f := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih =>
    simp only [total,List.map_cons,List.sum_cons,Int.mul_add] at ih ⊢
    omega

private theorem filteredScore (xs : List V) (m : V→Bool) :
    total xs (fun v => if m v then price (rank v) else 0) =
    ((xs.filter m).map (fun x=>MonoRank61.f (MonoRank61.r x))).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have hp := prices x
    cases h : m x <;> simp [total,h,List.filter,hp] at ih ⊢ <;> omega

theorem score_eq (m : V→Bool) : rankCost m=MonoRank61.score m := filteredScore pts m

theorem faceCost_eq (g : Graph) (p : Pair) : faceCost (missing g) p =
    (Capacity61.holes g p.1 p.2 false : Int) + Capacity61.holeRank g p.1 p.2 true -
    6*(Capacity61.holes g p.1 p.2 true : Int) := by
  unfold Capacity61.holes Capacity61.holeRank Capacity61.verts
  rw [←fin_range,filterNat,filterNat,filterNat]
  rw [Int.sub_eq_add_neg,←Int.neg_mul,←mulTotal,←addTotal,←addTotal]
  apply congrTotal
  intro v _
  have hr := ranks v
  cases hm : Capacity61.vertical g v.val <;> cases hi : v.val.testBit p.1.val <;>
    cases hj : v.val.testBit p.2.val <;>
    simp [cost,inCell,missing,Capacity61.hole,hm,hi,hj,hr] <;> omega

private theorem nextBit : ∀x : V,∀k : Ax,x.val.testBit k.val=false →
    x.val+2^k.val<128 ∧ x.val &&& (x.val+2^k.val)=x.val := by decide +kernel

theorem down_slots (g : Graph) (h : MonoRank61.Downset (missing g)) :
    Capacity61.HeavyHolesDown g := by
  intro x hx k hk bit high
  have info := nextBit ⟨x,hx⟩ ⟨k,hk⟩ bit
  have p := h ⟨x,hx⟩ ⟨x+2^k,info.1⟩ (by simpa [missing] using high) info.2
  simpa [missing] using p

private theorem sizeList (xs : List V) (g : Graph) :
    (xs.filter (missing g)).length=Capacity61.total (xs.map Fin.val) (Capacity61.hole g) := by
  induction xs with
  | nil => rfl
  | cons v xs ih =>
    cases h : Capacity61.vertical g v.val <;>
      simp [missing,Capacity61.hole,Capacity61.total,h,List.filter] at ih ⊢ <;> omega

theorem size_eq (g : Graph) : MonoRank61.size (missing g)=
    Capacity61.total (List.range 128) (Capacity61.hole g) := by
  rw [←fin_range]
  exact sizeList pts g

theorem hit_of_pos (g : Graph) (p : Pair) (pos : 0<Capacity61.holes g p.1 p.2 true) :
    ∃v : V, inCell v p true=true ∧ missing g v=true := by
  apply Classical.byContradiction
  intro hn
  have z : ∀v : V, (if (v.val.testBit p.1.val == true && v.val.testBit p.2.val == true)
        then (Capacity61.hole g v.val : Int) else 0)=0 := by
    intro v
    cases h : Capacity61.vertical g v.val <;> cases a : v.val.testBit p.1.val <;>
      cases b : v.val.testBit p.2.val <;> simp [Capacity61.hole,h,a,b]
    exact False.elim (hn ⟨v,by simp [inCell,a,b],by simp [missing,h]⟩)
  have empty : (Capacity61.holes g p.1 p.2 true : Int)=0 := by
    unfold Capacity61.holes Capacity61.verts
    rw [←fin_range,filterNat]
    exact (congrTotal pts _ _ (fun x _=>z x)).trans (zeroTotal pts)
  omega

#print axioms faceCost_eq
#print axioms score_eq
end PhysicalPrice61

