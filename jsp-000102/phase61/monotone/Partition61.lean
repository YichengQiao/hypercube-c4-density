import Capacity61
import Dense59

namespace Partition61

open Capacity61
set_option maxRecDepth 8000
set_option maxHeartbeats 1000000

def beam (g : Graph) (x k : Nat) : Nat :=
  (horizontal g false x k).toNat+(horizontal g true x k).toNat

def lightAt (g : Graph) (x k : Nat) : Nat := if x.testBit k then 0 else beam g x k

/-- Each legal edge occurs once, at the endpoint with a zero bit on its axis. -/
def edges (g : Graph) : Nat := total (List.range 128) fun x =>
  (vertical g x).toNat+total (List.range 7) (lightAt g x)

def dir (g : Graph) (k : Nat) : Nat :=
  if k=7 then total (List.range 128) (fun x=>(vertical g x).toNat)
  else total (List.range 128) (fun x=>lightAt g x k)

def matchBits (i j : Fin 7) (a b : Bool) (x : Nat) : Bool :=
  (x.testBit i.val == a) && (x.testBit j.val == b)

def sliced (g : Graph) (i j : Fin 7) (x : Nat) : Nat :=
  (vertical g x).toNat+total (outgoing i j x) (beam g x)

def cell (g : Graph) (i j : Fin 7) (a b : Bool) : Nat :=
  total ((List.range 128).filter (matchBits i j a b)) (sliced g i j)

private theorem totalAdd (l : List α) (f h : α→Nat) :
    total l (fun x=>f x+h x)=total l f+total l h := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [total,List.map_cons,List.sum_cons] at ih ⊢;omega

private theorem totalZero (l : List α) : total l (fun _=>0)=0 := by
  induction l with
  | nil => rfl
  | cons a l ih => simpa [total] using ih

private theorem swap (l : List α) (m : List β) (f : α→β→Nat) :
    total l (fun x=>total m (f x))=total m (fun j=>total l (fun x=>f x j)) := by
  induction l with
  | nil => exact (totalZero m).symm
  | cons a l ih =>
    change total m (f a)+total l _ = total m (fun j=>f a j + total l (fun x=>f x j))
    rw [totalAdd,ih]

private theorem filterTotal (l : List α) (p : α→Bool) (f : α→Nat) :
    total (l.filter p) f=total l (fun x=>if p x then f x else 0) := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    cases hx : p x <;> simpa [List.filter, hx,total] using
      (show (if p x then f x else 0)+total (l.filter p) f =
       (if p x then f x else 0)+total l (fun z=>if p z then f z else 0) by rw [ih])

theorem diag (g : Graph) (i j : Fin 7) (b : Bool) :
    cell g i j b b=Capacity61.cellEdges g i j b := by
  unfold cell sliced beam
  simp only [totalAdd]
  exact (Nat.add_assoc ..).symm

private def other (i j : Fin 7) := (List.range 7).filter fun k=>k != i.val && k != j.val

private theorem axesPerm : ∀i j : Fin 7, i≠j →
    (List.range 7).Perm (i.val::j.val::other i j) := by decide

private theorem permSum {l m : List Nat} (h : l.Perm m) : l.sum=m.sum := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp only [List.sum_cons];omega
  | swap _ _ _ => simp only [List.sum_cons];omega
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

private theorem row (g : Graph) (i j : Fin 7) (hne : i≠j) (x : Nat) :
    (vertical g x).toNat+total (List.range 7) (lightAt g x)=
      lightAt g x i.val+lightAt g x j.val+sliced g i j x := by
  have perm := permSum ((axesPerm i j hne).map (lightAt g x))
  change total (List.range 7) (lightAt g x)=lightAt g x i.val+
    (lightAt g x j.val+total (other i j) (lightAt g x)) at perm
  have rows : outgoing i j x=(other i j).filter (fun k=> !(x.testBit k)) := by
    simp [outgoing,other,List.filter_filter,Bool.and_comm]
  have pr : total (outgoing i j x) (beam g x)=total (other i j) (lightAt g x) := by
    rw [rows,filterTotal]
    apply congrArg List.sum;apply List.map_congr_left;intro z _
    cases hb : x.testBit z <;> simp [lightAt,hb]
  unfold sliced
  omega

private theorem quadrant (f : Nat→Nat) (l : List Nat) (i j : Fin 7) :
    total l f=total (l.filter (matchBits i j false false)) f+
      total (l.filter (matchBits i j false true)) f+
      total (l.filter (matchBits i j true false)) f+total (l.filter (matchBits i j true true)) f := by
  simp only [filterTotal,←totalAdd]
  apply congrArg List.sum
  apply List.map_congr_left
  intro x _
  cases hi : x.testBit i.val <;> cases hj : x.testBit j.val <;> simp [matchBits,hi,hj]

theorem partition (g : Graph) (i j : Fin 7) (hne : i≠j) :
    edges g=dir g i.val+dir g j.val+cell g i j false false+
      cell g i j false true+cell g i j true false+cell g i j true true := by
  have hh : edges g=total (List.range 128) (fun x=>lightAt g x i.val+lightAt g x j.val+sliced g i j x) := by
    unfold edges total;apply congrArg List.sum;apply List.map_congr_left;intro x _;exact row g i j hne x
  simp only [totalAdd] at hh
  have qq := quadrant (sliced g i j) (List.range 128) i j
  have hi := i.isLt
  have hj := j.isLt
  simp only [dir,if_neg (by omega : i.val≠7),if_neg (by omega :j.val≠7),cell]
  omega

theorem byDirection (g : Graph) : edges g=total (List.range 7) (dir g)+dir g 7 := by
  unfold edges
  rw [totalAdd,swap]
  have eq : total (List.range 7) (dir g)=total (List.range 7) (fun k=>total (List.range 128) (fun x=>lightAt g x k)) := by
    apply congrArg List.sum;apply List.map_congr_left;intro k hk
    have h:=List.mem_range.mp hk
    simp [dir,show k≠7 by omega]
  rw [eq]
  simp only [dir,if_true]
  omega

private theorem fill (g : Graph) (l : List Nat) :
    total l (fun x=>(vertical g x).toNat)+total l (hole g)=l.length := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    have hh : (vertical g x).toNat+hole g x=1 := by cases h : vertical g x <;> simp [hole,h]
    simp only [total,List.map_cons,List.sum_cons,List.length_cons] at ih ⊢
    omega

theorem verticalHoles (g : Graph) :
    dir g 7+total (List.range 128) (hole g)=128 := by
  simpa [dir] using fill g (List.range 128)

/-- Sparse physical codes, grouped by their base on the downstairs Q7. -/
def packets (x : Nat) : List Nat :=
  (8*x+7)::((List.range 7).filter fun k => !(x.testBit k)).flatMap
    (fun k=>[8*x+k,8*(x+128)+k])

private theorem appendTotal (l m : List α) (f : α→Nat) :
    total (l++m) f=total l f+total m f := by
  induction l with
  | nil => simp [total]
  | cons a l ih => simp only [List.cons_append,total,List.map_cons,List.sum_cons] at ih ⊢;omega

private theorem flatTotal (l : List α) (s : α→List β) (f : β→Nat) :
    total (l.flatMap s) f=total l (fun x=>total (s x) f) := by
  induction l with
  | nil => rfl
  | cons x l ih => simp only [List.flatMap_cons,appendTotal,ih];rfl

private theorem packetTotal (g : Graph) (x : Nat) :
    total (packets x) (fun e=>(g e).toNat)=(vertical g x).toNat+total (List.range 7) (lightAt g x) := by
  change _+ total _ _ = _+_
  rw [flatTotal,filterTotal]
  congr 1
  apply congrArg List.sum;apply List.map_congr_left;intro k _
  cases h : x.testBit k <;> simp [lightAt,beam,h,total,horizontal]

private def block (x : Nat) := (List.range 8).map (fun k=>8*x+k)
private def legal (x : Nat) := (block x).filter (fun e=> !Nat.testBit (e/8) (e%8))

private theorem rawRange (n : Nat) : List.range (8*n)=(List.range n).flatMap block := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.mul_succ,List.range_add,List.range_succ (n:=n),List.flatMap_append,ih]
    simp [block]

private theorem allRows : Dense59.edges=(List.range 256).flatMap legal := by
  unfold Dense59.edges
  rw [show 2048=8*256 by decide,rawRange,List.filter_flatMap]
  rfl

private theorem packLocal : ∀ x : Fin 128, (packets x.val).Perm (legal x.val++legal (x.val+128)) := by
  decide +kernel

private theorem halves (n : Nat) (f : Nat→Nat) :
    total (List.range (n+n)) f=total (List.range n) (fun x=>f x+f (x+n)) := by
  rw [List.range_add,appendTotal,totalAdd]
  simp [total,List.map_map,Function.comp_def,Nat.add_comm]

/-- Equality to the frozen sparse-code count of all 1,024 physical eight-cube edges. -/
theorem canonicalEdges (g : Graph) : edges g=Dense59.count Dense59.edges g := by
  let f := fun e=>(g e).toNat
  change edges g=total Dense59.edges f
  rw [allRows,flatTotal,show 256=128+128 by decide,halves]
  unfold edges
  apply congrArg List.sum;apply List.map_congr_left;intro x hx
  have hp := permSum ((packLocal ⟨x,List.mem_range.mp hx⟩).map f)
  change total (packets x) f=total (legal x++legal (x+128)) f at hp
  rw [appendTotal] at hp
  exact (packetTotal g x).symm.trans hp

private theorem single : ∀ k : Fin 8, ((List.range 7).filter (fun j=>decide (j=k.val)))=
    (if k.val=7 then [] else [k.val]) := by decide

private theorem lightGate (g : Graph) (k : Fin 8) (x j : Nat) (hj : j<7) :
    lightAt (Dense59.axis g k.val) x j = if j=k.val then lightAt g x j else 0 := by
  have h8 : j%8=j := Nat.mod_eq_of_lt (by omega)
  cases hb : x.testBit j <;> by_cases same : j=k.val <;>
    simp [lightAt,beam,horizontal,Dense59.axis,Nat.mul_add_mod_self_left,h8,same,hb,Nat.mod_eq_of_lt k.isLt]

private theorem gatedRow (g : Graph) (k : Fin 8) (x : Nat) :
    (vertical (Dense59.axis g k.val) x).toNat+
    total (List.range 7) (lightAt (Dense59.axis g k.val) x) =
    if k.val=7 then (vertical g x).toNat else lightAt g x k.val := by
  have hh : total (List.range 7) (lightAt (Dense59.axis g k.val) x) =
       total ((List.range 7).filter (fun j=>decide (j=k.val))) (lightAt g x) := by
    rw [filterTotal]
    apply congrArg List.sum;apply List.map_congr_left
    intro j hj
    simpa using lightGate g k x j (List.mem_range.mp hj)
  rw [hh,single]
  by_cases h : k.val=7
  · simp [total,vertical,Dense59.axis,Nat.mul_add_mod_self_left,h]
  · have neq : 7≠k.val := Ne.symm h
    simp [total,vertical,Dense59.axis,Nat.mul_add_mod_self_left,neq,h]

theorem canonicalDir (g : Graph) (k : Fin 8) :
    dir g k.val=Dense59.count Dense59.edges (Dense59.axis g k.val) := by
  rw [←canonicalEdges]
  by_cases h : k.val=7
  · unfold edges;rw [dir,if_pos h]
    apply congrArg List.sum;apply List.map_congr_left;intro x _
    simpa only [h,if_true] using (gatedRow g k x).symm
  · unfold edges;rw [dir,if_neg h]
    apply congrArg List.sum;apply List.map_congr_left;intro x _
    simpa only [if_neg h] using (gatedRow g k x).symm

#print axioms diag
#print axioms partition
#print axioms byDirection
#print axioms verticalHoles
#print axioms canonicalEdges
#print axioms canonicalDir

end Partition61
