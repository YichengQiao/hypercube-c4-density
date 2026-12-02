import Monotone61

namespace Envelope62
open Incidence61 Partition61
abbrev Graph := Capacity61.Graph

def address (x : Nat) : V := ⟨x%128,Nat.mod_lt _ (by decide)⟩
def shaded (g : Graph) (D : V→Bool) (e : Nat) : Bool :=
  g e && !(decide (e%8=7) && D (address (e/8)))
def extra (g : Graph) (D : V→Bool) (v : V) := D v && Capacity61.vertical g v.val
def Covers (g : Graph) (D : V→Bool) := ∀v,PhysicalPrice61.missing g v=true → D v=true

private theorem address_id (v : V) : address v.val=v :=
  Fin.ext (Nat.mod_eq_of_lt v.isLt)
private theorem vert (g : Graph) (D : V→Bool) (x : Nat) :
    Capacity61.vertical (shaded g D) x=(Capacity61.vertical g x && !(D (address x))) := by
  have h : (8*x+7)/8=x := by omega
  have k : (8*x+7)%8=7 := by omega
  simp [Capacity61.vertical,shaded,h,k]

private theorem hor (g : Graph) (D : V→Bool) (b : Bool) (x k : Nat) (hk : k<7) :
    Capacity61.horizontal (shaded g D) b x k=Capacity61.horizontal g b x k := by
  have e : (8*(x+128*b.toNat)+k)%8≠7 := by omega
  simp only [Capacity61.horizontal,shaded,decide_eq_false e,Bool.false_and,Bool.not_false,Bool.and_true]

theorem missing (g : Graph) (D : V→Bool) (cov : Covers g D) :
    PhysicalPrice61.missing (shaded g D)=D := by
  funext v
  have hl := cov v
  simp only [PhysicalPrice61.missing,vert,address_id] at hl ⊢
  cases hv : Capacity61.vertical g v.val <;> cases hd : D v <;> simp_all

private theorem sq_shaded (g : Graph) (D : V→Bool) (sq : Capacity61.NoQ8Square g) :
    Capacity61.NoQ8Square (shaded g D) := by
  intro x hx a b ne ha hb
  have s := sq x hx a b ne ha hb
  cases e : g (8*x+a.val) <;> cases f : g (8*(x+2^b.val)+a.val) <;>
    cases j : g (8*x+b.val) <;> cases k : g (8*(x+2^a.val)+b.val) <;>
    simp [shaded,e,f,j,k] at s ⊢

private theorem layerEq (g : Graph) (D : V→Bool) (i j : Ax) (b t : Bool) :
    Capacity61.layer (shaded g D) i j b t=Capacity61.layer g i j b t := by
  unfold Capacity61.layer Capacity61.total
  apply congrArg List.sum
  apply List.map_congr_left
  intro x _
  apply congrArg List.sum
  apply List.map_congr_left
  intro k hk
  have hh := (List.mem_filter.mp hk).1
  rw [hor g D t x k (List.mem_range.mp hh)]

def pad (g : Graph) (D : V→Bool) (p : Pair) (b : Bool) :=
  Capacity61.total (Capacity61.verts p.1 p.2 b) fun x=>(extra g D (address x)).toNat

private theorem totalCongr (xs : List α) (f h : α→Nat) (eqn : ∀x∈xs,f x=h x) :
    Capacity61.total xs f=Capacity61.total xs h := congrArg List.sum (List.map_congr_left eqn)
private theorem totalAdd (xs : List α) (f h : α→Nat) :
    Capacity61.total xs (fun x=>f x+h x)=Capacity61.total xs f+Capacity61.total xs h := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [Capacity61.total,List.map_cons,List.sum_cons] at ih ⊢;omega

theorem diagDiff (g : Graph) (D : V→Bool) (p : Pair) (b : Bool) :
    cell g p.1 p.2 b b=Capacity61.cellEdges (shaded g D) p.1 p.2 b+pad g D p b := by
  rw [diag]
  unfold Capacity61.cellEdges
  rw [layerEq,layerEq]
  let xs := Capacity61.verts p.1 p.2 b
  have t := totalCongr xs (fun x=>(Capacity61.vertical g x).toNat)
      (fun x=>(Capacity61.vertical (shaded g D) x).toNat+(extra g D (address x)).toNat) (by
    intro x hx
    have hx' := List.mem_range.mp (List.mem_filter.mp hx).1
    have ax : (address x).val=x := Nat.mod_eq_of_lt hx'
    simp only [vert,extra,ax]
    cases Capacity61.vertical g x <;> cases D (address x) <;> decide)
  rw [totalAdd] at t
  change Capacity61.total xs _ + _ + _ = Capacity61.total xs _ + _ + _ + Capacity61.total xs _
  omega

def charge (p : Pair) (v : V) : Int := (inCell v p false).toNat + (inCell v p true).toNat
def weight (r : Nat) : Int := ([21,15,11,9,9,11,15,21] : List Int)[r]?.getD 0
def bill (m : V→Bool) : Int := total pts fun v=> if m v then weight (rank v) else 0
private theorem weights : ∀v : V,total pairs (fun p=>charge p v)=weight (rank v) := by decide +kernel

private theorem doubleCharge (m : V→Bool) :
    total pairs (fun p=>total pts fun v=>if m v then charge p v else 0)=bill m := by
  unfold bill
  rw [Incidence61.swap]
  apply congrTotal
  intro v _
  cases h : m v <;> simp only [h,Bool.false_eq_true,↓reduceIte]
  · exact zeroTotal pairs
  · exact weights v

private theorem finPts : pts.map Fin.val=List.range 128 := by decide +kernel
private theorem filtered (xs : List V) (b : Nat→Bool) (f : Nat→Nat) :
    (Capacity61.total ((xs.map Fin.val).filter b) f : Int) =
    total xs (fun v=>if b v.val then (f v.val : Int) else 0) := by
  induction xs with
  | nil => rfl
  | cons v xs ih =>
    cases hv : b v.val <;> simp [total,Capacity61.total,hv,List.filter] at ih ⊢ <;> omega

private theorem padPrice (g : Graph) (D : V→Bool) (p : Pair) :
    (pad g D p false : Int)+pad g D p true=
    total pts fun v=>if extra g D v then charge p v else 0 := by
  unfold pad Capacity61.verts
  rw [←finPts,filtered,filtered,←addTotal]
  apply congrTotal
  intro v _
  rw [address_id]
  cases he : extra g D v <;> cases hi : v.val.testBit p.1.val <;>
    cases hj : v.val.testBit p.2.val <;> simp [charge,inCell,he,hi,hj]

private theorem differ : ∀p∈pairs,p.1≠p.2 := by decide +kernel
private theorem directionSum (g : Graph) :
    total axes (fun i=>(dir g i.val:Int))+(dir g 7:Int)=edges g := by
  have h := byDirection g
  change (dir g 0:Int)+((dir g 1:Int)+((dir g 2:Int)+((dir g 3:Int)+
    ((dir g 4:Int)+((dir g 5:Int)+((dir g 6:Int)+0))))))+(dir g 7:Int)=edges g
  change edges g=(dir g 0+(dir g 1+(dir g 2+(dir g 3+(dir g 4+(dir g 5+(dir g 6+0)))))))+dir g 7 at h
  omega

/-- A price on an arbitrary downward superset of the actual missing crossing mask. -/
theorem physical_price (g : Graph) (D : V→Bool) (cov : Covers g D) (down : MonoRank61.Downset D)
    (sq : Capacity61.NoQ8Square g) (c6 : Monotone61.Caps6 g) (c5 : Monotone61.Caps5 g) :
    15*(edges g:Int)+6*(dir g 7:Int)+MonoRank61.score D≤10920+bill (extra g D) := by
  let f := shaded g D
  have mf : PhysicalPrice61.missing f=D := missing g D cov
  have sf := sq_shaded g D sq
  have downF := PhysicalPrice61.down_slots f (mf ▸ down)
  let d := fun k : Ax=>(dir g k.val:Int)
  have point (p : Pair) (hp : p∈pairs) :
      ((edges g:Int)-d p.1-d p.2)+faceCost D p ≤520+
      total pts (fun v=>if extra g D v then charge p v else 0) := by
    have ne := differ p hp
    have part := partition g p.1 p.2 ne
    have b := c6 p.1 p.2 ne false true
    have c := c6 p.1 p.2 ne true false
    have t := Capacity61.cell11_global f p.1 p.2 ne sf downF
    have l0 : Capacity61.layer f p.1 p.2 false false≤56 := by rw [layerEq g D]; exact c5 _ _ ne false
    have l1 : Capacity61.layer f p.1 p.2 false true≤56 := by rw [layerEq g D]; exact c5 _ _ ne true
    have z := Capacity61.cell00 f p.1 p.2 ne l0 l1
    have dt : cell g p.1 p.2 true true = Capacity61.cellEdges f p.1 p.2 true+pad g D p true :=
      diagDiff g D p true
    have df : cell g p.1 p.2 false false = Capacity61.cellEdges f p.1 p.2 false+pad g D p false :=
      diagDiff g D p false
    have face := PhysicalPrice61.faceCost_eq f p
    rw [mf] at face
    rw [←padPrice,face]
    dsimp [d]
    omega
  have agg := leTotal pairs _ _ point
  rw [addTotal,sumNormals,price_identity,addTotal,doubleCharge,PhysicalPrice61.score_eq] at agg
  have size : total pairs (fun _=>520)=10920 := by decide
  have ds := directionSum g
  change total axes d+(dir g 7:Int)=edges g at ds
  omega

#print axioms physical_price
end Envelope62
