import Envelope62

namespace Support62
open Incidence61 Partition61 Envelope62
abbrev Graph := Capacity61.Graph
private theorem mono (xs : List α) (f k : α→Nat) (h : ∀x∈xs,f x≤k x) :
    Capacity61.total xs f≤Capacity61.total xs k := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    have y := ih (fun t ht=>h t (by simp [ht]))
    have z := h x (by simp)
    simp only [Capacity61.total,List.map_cons,List.sum_cons] at y ⊢
    omega

theorem padSmall (g : Graph) (D : V→Bool) (p : Pair) (b : Bool) :
    pad g D p b≤Capacity61.holes (shaded g D) p.1 p.2 b := by
  apply mono
  intro x hx
  have hb := List.mem_range.mp (List.mem_filter.mp hx).1
  have ax : (address x).val=x := Nat.mod_eq_of_lt hb
  have h : (8*x+7)/8=x := by omega
  have k : (8*x+7)%8=7 := by omega
  simp only [extra,Capacity61.hole,Capacity61.vertical,shaded,k,h,ax,decide_true,Bool.true_and]
  cases D (address x) <;> cases g (8*x+7) <;> decide

private theorem sqSub (g : Graph) (D : V→Bool) (sq : Capacity61.NoQ8Square g) :
    Capacity61.NoQ8Square (shaded g D) := by
  intro x hx a b ne ha hb
  have s := sq x hx a b ne ha hb
  cases e : g (8*x+a.val) <;> cases f : g (8*(x+2^b.val)+a.val) <;>
    cases j : g (8*x+b.val) <;> cases k : g (8*(x+2^a.val)+b.val) <;>
    simp [shaded,e,f,j,k] at s ⊢

def PairFloor (g : Graph) := ∀p∈pairs,508+dir g p.1.val+dir g p.2.val<edges g
private theorem differ : ∀p∈pairs,p.1≠p.2 := by decide +kernel

theorem low (g : Graph) (D : V→Bool) (cov : Covers g D) (down : MonoRank61.Downset D)
    (sq : Capacity61.NoQ8Square g) (c6 : Monotone61.Caps6 g) (floor : PairFloor g) :
    ∀v,MonoRank61.r v≤2→D v=true := by
  let f := shaded g D
  have mf : PhysicalPrice61.missing f=D := missing _ _ cov
  have sf := sqSub g D sq
  have slots := PhysicalPrice61.down_slots f (mf ▸ down)
  apply low_filled D (fun x y sub yes=>down x y yes sub)
  intro p hp
  have ne := differ p hp
  have part := partition g p.1 p.2 ne
  have a := c6 _ _ ne false false
  have b := c6 _ _ ne false true
  have c := c6 _ _ ne true false
  have face := Capacity61.cell11_global f p.1 p.2 ne sf slots
  have diff : cell g p.1 p.2 true true=Capacity61.cellEdges f p.1 p.2 true+pad g D p true :=
    diagDiff g D p true
  have cap : pad g D p true≤Capacity61.holes f p.1 p.2 true := padSmall .. 
  have sm := floor p hp
  rw [←mf]
  apply PhysicalPrice61.hit_of_pos
  omega

private theorem split (xs : List V) (g : Graph) (D : V→Bool) (cov : Covers g D) :
    (xs.filter D).length=(xs.filter (PhysicalPrice61.missing g)).length+
      (xs.filter (extra g D)).length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have h := cov x
    cases hv : Capacity61.vertical g x.val <;> cases hd : D x <;>
      simp [extra,PhysicalPrice61.missing,hv,hd,List.filter] at h ⊢ <;> omega

theorem sizes (g : Graph) (D : V→Bool) (cov : Covers g D) :
    MonoRank61.size D+dir g 7=128+MonoRank61.size (extra g D) := by
  have s := split pts g D cov
  change MonoRank61.size D=MonoRank61.size (PhysicalPrice61.missing g)+MonoRank61.size (extra g D) at s
  have h := PhysicalPrice61.size_eq g
  have t := verticalHoles g
  omega

private theorem weightMax : ∀v : V,weight (rank v)≤21 := by decide +kernel
private theorem boundBill (xs : List V) (M : V→Bool) :
    total xs (fun v=>if M v then weight (rank v) else 0)≤21*((xs.filter M).length:Int) := by
  induction xs with
  | nil => simp [total]
  | cons v xs ih =>
    have h := weightMax v
    cases hv : M v <;> simp [total,hv,List.filter] at ih ⊢ <;> omega

theorem bill21 (M : V→Bool) : bill M≤21*(MonoRank61.size M:Int) := boundBill pts M

private theorem sumDir (g : Graph) : edges g=dir g 0+dir g 1+dir g 2+
    dir g 3+dir g 4+dir g 5+dir g 6+dir g 7 := by
  have h := byDirection g
  change edges g=(dir g 0+(dir g 1+(dir g 2+(dir g 3+(dir g 4+(dir g 5+(dir g 6+0)))))))+dir g 7 at h
  omega

theorem richFloor (g : Graph) (hg : edges g=683) (rich : Monotone61.Rich g) : PairFloor g := by
  have s := sumDir g
  have l0 := rich (0 : Fin 8)
  change 85≤dir g 0 at l0
  have l1 := rich (1 : Fin 8)
  change 85≤dir g 1 at l1
  have l2 := rich (2 : Fin 8)
  change 85≤dir g 2 at l2
  have l3 := rich (3 : Fin 8)
  change 85≤dir g 3 at l3
  have l4 := rich (4 : Fin 8)
  change 85≤dir g 4 at l4
  have l5 := rich (5 : Fin 8)
  change 85≤dir g 5 at l5
  have l6 := rich (6 : Fin 8)
  change 85≤dir g 6 at l6
  have l7 := rich (7 : Fin 8)
  change 85≤dir g 7 at l7
  intro p hp
  simp only [pairs,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e
  all_goals subst p
  · change 508+dir g 0+dir g 1<edges g
    omega
  · change 508+dir g 0+dir g 2<edges g
    omega
  · change 508+dir g 0+dir g 3<edges g
    omega
  · change 508+dir g 0+dir g 4<edges g
    omega
  · change 508+dir g 0+dir g 5<edges g
    omega
  · change 508+dir g 0+dir g 6<edges g
    omega
  · change 508+dir g 1+dir g 2<edges g
    omega
  · change 508+dir g 1+dir g 3<edges g
    omega
  · change 508+dir g 1+dir g 4<edges g
    omega
  · change 508+dir g 1+dir g 5<edges g
    omega
  · change 508+dir g 1+dir g 6<edges g
    omega
  · change 508+dir g 2+dir g 3<edges g
    omega
  · change 508+dir g 2+dir g 4<edges g
    omega
  · change 508+dir g 2+dir g 5<edges g
    omega
  · change 508+dir g 2+dir g 6<edges g
    omega
  · change 508+dir g 3+dir g 4<edges g
    omega
  · change 508+dir g 3+dir g 5<edges g
    omega
  · change 508+dir g 3+dir g 6<edges g
    omega
  · change 508+dir g 4+dir g 5<edges g
    omega
  · change 508+dir g 4+dir g 6<edges g
    omega
  · change 508+dir g 5+dir g 6<edges g
    omega

#print axioms low
#print axioms sizes
end Support62
