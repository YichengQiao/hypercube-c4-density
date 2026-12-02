import Envelope62

namespace Quad62

open Capacity61
set_option maxHeartbeats 16000000
set_option maxRecDepth 32000

def points (i j : Fin 7) (a b : Bool) := (List.range 128).filter (Partition61.matchBits i j a b)
def holes (g : Graph) (i j : Fin 7) (a b : Bool) := total (points i j a b) (hole g)
def layer (g : Graph) (i j : Fin 7) (a b top : Bool) := total (points i j a b) fun x =>
  total (outgoing i j x) fun k => (horizontal g top x k).toNat

private theorem addT (xs : List α) (f h : α→Nat) :
    total xs (fun x=>f x+h x)=total xs f+total xs h := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [total,List.map_cons,List.sum_cons] at ih ⊢; omega

private theorem constT (xs : List α) (n : Nat) : total xs (fun _=>n)=xs.length*n := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih =>
    simp only [total,List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul] at ih ⊢
    omega

private theorem sum_le (xs : List α) (f h : α→Nat) (pr : ∀x∈xs, f x≤h x) :
    total xs f≤total xs h := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    have p:=pr x (by simp)
    have q:=ih (fun t ht=>pr t (by simp [ht]))
    simp only [total,List.map_cons,List.sum_cons] at q ⊢
    omega

private theorem fill (xs : List Nat) (g : Graph) :
    total xs (fun x=>(vertical g x).toNat)+total xs (hole g)=xs.length := by
  rw [←addT]
  have h : ∀x, (vertical g x).toNat+hole g x=1 := by
    intro x; unfold hole; cases vertical g x <;> rfl
  simp only [h]; rw [constT]; omega

private theorem tableSize : ∀(i j : Fin 7),i≠j→∀ a b : Bool, (points i j a b).length=32 := by decide +kernel

private theorem physicalSplit (g : Graph) (i j : Fin 7) (a b : Bool) :
    Partition61.cell g i j a b = total (points i j a b) (fun x=>(vertical g x).toNat) +
    total (points i j a b) (fun x=>total (outgoing i j x) (Partition61.beam g x)) := by
  exact addT _ _ _

theorem fiveCap (g : Graph) (i j : Fin 7) (ne : i≠j) (a b : Bool)
    (bottom : layer g i j a b false ≤56) (top : layer g i j a b true ≤56) :
    Partition61.cell g i j a b + holes g i j a b ≤144 := by
  have eqn : ∀x, total (outgoing i j x) (Partition61.beam g x) =
      total (outgoing i j x) (fun k=>(horizontal g false x k).toNat)+
      total (outgoing i j x) (fun k=>(horizontal g true x k).toNat) := fun x=>addT _ _ _
  have f:=fill (points i j a b) g
  rw [tableSize i j ne a b] at f
  rw [physicalSplit]; simp only [eqn]; rw [addT]
  unfold holes; unfold layer at bottom top; omega

private def freeAxes (i j : Fin 7) := (List.range 7).filter fun k => k != i.val && k != j.val
def freeRank (i j : Fin 7) (x : Nat) := ((freeAxes i j).filter fun k=>x.testBit k).length
private theorem outFilter (i j : Fin 7) (x : Nat) :
    outgoing i j x=(freeAxes i j).filter (fun k=> !x.testBit k) := by
  simp only [freeAxes,outgoing,List.filter_filter]
  congr 1; funext k; simp [Bool.and_comm]
private theorem filterCount (l : List α) (f : α→Bool) :
    (l.filter (fun x => !f x)).length+(l.filter f).length=l.length := by
  induction l with
  | nil => rfl
  | cons x l ih => cases hx : f x <;> simp [List.filter_cons,hx] <;> omega
private theorem axisCount : ∀(i j : Fin 7), i≠j→(freeAxes i j).length=5 := by decide +kernel
private theorem ranks (i j : Fin 7) (ne : i≠j) (x : Nat) :
    (outgoing i j x).length+freeRank i j x=5 := by
  rw [outFilter]; unfold freeRank
  rw [filterCount,axisCount i j ne]

private theorem congrT (xs : List α) (f h : α→Nat) (pr : ∀x∈xs,f x=h x) :
    total xs f=total xs h := by
  exact Nat.le_antisymm (sum_le _ _ _ fun x hx=>Nat.le_of_eq (pr x hx))
    (sum_le _ _ _ fun x hx=>Nat.le_of_eq (pr x hx).symm)

private theorem filtT (xs : List α) (p : α→Bool) (f : α→Nat) :
    total (xs.filter p) f=total xs (fun x=>if p x then f x else 0) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases hp : p x <;> simp [total,List.filter_cons,hp] at ih ⊢ <;> omega
private theorem swapT (xs : List α) (ys : List β) (f : α→β→Nat) :
    total xs (fun x=>total ys (f x))=total ys (fun y=>total xs (fun x=>f x y)) := by
  induction xs with
  | nil => change 0=total ys (fun _=>0); simp [constT]
  | cons x xs ih =>
    change total ys (f x)+total xs (fun z=>total ys (f z)) =
      total ys (fun y=>f x y + total xs (fun z=>f z y))
    rw [addT,ih]
private theorem permT {l m : List α} (p : l.Perm m) (f : α→Nat) : total l f=total m f := by
  induction p with
  | nil => rfl
  | cons x p ih => simp only [total,List.map_cons,List.sum_cons] at ih ⊢; omega
  | swap x y l => simp only [total,List.map_cons,List.sum_cons]; omega
  | trans p q hp hq => exact hp.trans hq
private theorem appendT (xs ys : List α) (f : α→Nat) : total (xs++ys) f=total xs f+total ys f := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih => simp only [List.cons_append,total,List.map_cons,List.sum_cons] at ih ⊢;omega
private theorem flatT (xs : List α) (h : α→List β) (f : β→Nat) :
    total (xs.flatMap h) f=total xs (fun x=>total (h x) f) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.flatMap_cons,appendT,ih];rfl

private def bottom (k : Nat) := (List.range 128).filter (fun x=> !x.testBit k)
private theorem axisEnds : ∀k : Fin 7, ((bottom k.val).flatMap (fun x=>[x,x+2^k.val])).Perm (List.range 128) := by decide +kernel
private theorem bitFacts : ∀ (x : Fin 128) (k : Fin 7), x.val.testBit k.val=false →
    x.val+2^k.val<128 ∧ x.val &&& (x.val+2^k.val)=x.val ∧
    ∀(s : Fin 7),s≠k → (x.val+2^k.val).testBit s.val=x.val.testBit s.val := by decide +kernel

private theorem axisSum (i j : Fin 7) (a b : Bool) (k : Nat) (free : k∈freeAxes i j)
    (f : Nat→Nat) :
    total (points i j a b) (fun x=>if !x.testBit k then f x+f (x+2^k) else 0)=total (points i j a b) f := by
  obtain ⟨hk,hf⟩:=List.mem_filter.mp free
  have hk' := List.mem_range.mp hk
  have hi : i≠(⟨k,hk'⟩ : Fin 7) := by
    intro hh; have hh' := congrArg Fin.val hh; simp at hh'; simp [hh'] at hf
  have hj : j≠(⟨k,hk'⟩ : Fin 7) := by
    intro hh; have hh' := congrArg Fin.val hh; simp at hh'; simp [hh'] at hf
  let gate := Partition61.matchBits i j a b
  let g := fun x => if gate x then f x else 0
  have hh:=permT (axisEnds ⟨k,hk'⟩) g
  rw [flatT] at hh
  have loc : ∀x∈bottom k, total [x,x+2^k] g=(if gate x then f x+f (x+2^k) else 0) := by
    intro x hx
    obtain ⟨hx,hb⟩:=List.mem_filter.mp hx
    have low : x.testBit k=false := by simpa using hb
    have inf:=bitFacts ⟨x,List.mem_range.mp hx⟩ ⟨k,hk'⟩ low
    have keep : gate (x+2^k)=gate x := by
      unfold gate Partition61.matchBits; rw [inf.2.2 i hi,inf.2.2 j hj]
    simp [g,total,keep]; cases gate x <;> simp
  rw [congrT _ _ _ loc] at hh
  unfold bottom at hh; rw [filtT] at hh
  unfold points; rw [filtT,filtT]
  refine Eq.trans (congrT _ _ _ ?_) hh
  intro x _; change (if gate x then (if !x.testBit k then _ else 0) else 0) = _
  cases gate x <;> cases x.testBit k <;> rfl

private theorem incidence (i j : Fin 7) (ne : i≠j) (a b : Bool) (f : Nat→Nat) :
    total (points i j a b) (fun x=>total (outgoing i j x) (fun k=>f x+f (x+2^k))) =
    5 * total (points i j a b) f := by
  have eqn : ∀x, total (outgoing i j x) (fun k=>f x+f (x+2^k)) =
      total (freeAxes i j) (fun k=>if !x.testBit k then f x+f (x+2^k) else 0) := by
    intro x; rw [outFilter,filtT]
  simp only [eqn]; rw [swapT]
  rw [congrT _ _ _ (fun k hk=>axisSum i j a b k hk f),constT,axisCount i j ne]

private theorem slots (i j : Fin 7) (ne : i≠j) (a b : Bool) :
    total (points i j a b) (fun x=>(outgoing i j x).length)=80 := by
  have both:=incidence i j ne a b (fun _=>1)
  rw [constT,tableSize i j ne a b] at both
  have cnt : ∀x, total (outgoing i j x) (fun _=>1+1)=
      (outgoing i j x).length+(outgoing i j x).length := by intro x; rw [constT]; omega
  simp only [cnt] at both; rw [addT] at both; omega


private theorem geometry {x k : Nat} {i j : Fin 7} {a b : Bool}
    (hx : x∈points i j a b) (hk : k∈outgoing i j x) : x<128 ∧ k<7 ∧ x.testBit k=false := by
  obtain ⟨hx,_⟩:=List.mem_filter.mp hx
  obtain ⟨hk,hl⟩:=List.mem_filter.mp hk
  exact ⟨List.mem_range.mp hx,List.mem_range.mp hk,by simpa using (Bool.and_eq_true_iff.mp hl).2⟩
private theorem square {g : Graph} (sq : NoQ8Square g) {x k : Nat}
    (hx : x<128) (hk : k<7) (low : x.testBit k=false) :
    (vertical g x && vertical g (x+2^k) && horizontal g false x k && horizontal g true x k)=false := by
  have h := sq x (by omega) 7 ⟨k,by omega⟩ (by intro he; have hh:=congrArg Fin.val he; simp at hh;omega)
    (Nat.testBit_lt_two_pow (by simpa using hx)) low
  simpa [vertical,horizontal] using h

/-- An arbitrary fixed quadrant has 80 free-direction slots. A slot with both
horizontal edges needs a missing heavy endpoint. Each missing endpoint touches
exactly five slots. -/
theorem holeCap (g : Graph) (sq : NoQ8Square g) (i j : Fin 7) (ne : i≠j) (a b : Bool) :
    Partition61.cell g i j a b ≤112+4*holes g i j a b := by
  let v:=points i j a b
  have row : ∀x∈v, total (outgoing i j x) (Partition61.beam g x) ≤
      (outgoing i j x).length+total (outgoing i j x) (fun k=>hole g x+hole g (x+2^k)) := by
    intro x hx
    have h:=sum_le (outgoing i j x) (Partition61.beam g x)
      (fun k=>1+(hole g x+hole g (x+2^k))) (by
        intro k hk
        obtain ⟨lx,lk,lb⟩:=geometry hx hk
        have z:=arbitrarySlot _ _ _ _ (square sq lx lk lb)
        change (horizontal g false x k).toNat+(horizontal g true x k).toNat ≤
          1+((!vertical g x).toNat+(!vertical g (x+2^k)).toNat)
        omega)
    rw [addT,constT] at h; omega
  have h:=sum_le v _ _ row
  rw [addT,slots i j ne a b,incidence i j ne a b] at h
  have f:=fill v g
  have sz : v.length=32 := tableSize i j ne a b
  rw [sz] at f
  rw [physicalSplit]; unfold holes; dsimp only [v] at h f;omega

def envelopePrice (D : Fin 128→Bool) (i j : Fin 7) (a b : Bool) : Int :=
  Incidence61.total (points i j a b) fun x=>if D (Envelope62.address x) then 4-(freeRank i j x : Int) else 0
def excess (g : Graph) (D : Fin 128→Bool) (i j : Fin 7) (a b : Bool) :=
  total (points i j a b) (fun x=>(Envelope62.extra g D (Envelope62.address x)).toNat)

private theorem here (x : Nat) (lx : x<128) : Envelope62.address x=⟨x,lx⟩ :=
  Fin.ext (Nat.mod_eq_of_lt lx)

private theorem envelopeSlot {g : Graph} {D : Fin 128→Bool} (sq : NoQ8Square g)
    (cov : Envelope62.Covers g D) (down : MonoRank61.Downset D) {x k : Nat}
    (hx : x<128) (hk : k<7) (low : x.testBit k=false) :
    Partition61.beam g x k ≤1+(D (Envelope62.address x)).toNat := by
  have inf:=bitFacts ⟨x,hx⟩ ⟨k,hk⟩ low
  rw [here x hx]
  cases hd : D ⟨x,hx⟩ with
  | true => unfold Partition61.beam; cases horizontal g false x k <;> cases horizontal g true x k <;> decide
  | false =>
    have hn (y : Fin 128) (hy : MonoRank61.sub ⟨x,hx⟩ y) : vertical g y.val=true := by
      cases hv : vertical g y.val with
      | true => rfl
      | false => have hc:=cov y (by simp [PhysicalPrice61.missing,hv])
                 have contra:=down ⟨x,hx⟩ y hc hy
                 simp [hd] at contra
    have h0:=hn ⟨x,hx⟩ (by simp [MonoRank61.sub])
    have h1:=hn ⟨x+2^k,inf.1⟩ inf.2.1
    have s:=square sq hx hk low
    simp only [h0,h1,Bool.true_and] at s
    unfold Partition61.beam
    cases p : horizontal g false x k <;> cases q : horizontal g true x k <;> simp [p,q] at s ⊢

private theorem priceSum (xs : List Nat) (i j : Fin 7) (ne : i≠j) (g : Graph)
    (D : Fin 128→Bool) (cov : Envelope62.Covers g D) (bound : ∀x∈xs,x<128) :
    (total xs (fun x=>(outgoing i j x).length*(D (Envelope62.address x)).toNat) : Int) =
    Incidence61.total xs (fun x=>if D (Envelope62.address x) then 4-(freeRank i j x : Int) else 0)+
    (total xs (hole g):Int)+(total xs (fun x=>(Envelope62.extra g D (Envelope62.address x)).toNat):Int) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have hx:=bound x (by simp)
    have h:=ih (fun z hz=>bound z (by simp [hz]))
    have r:=ranks i j ne x
    have dc:=cov ⟨x,hx⟩
    simp only [PhysicalPrice61.missing] at dc
    simp only [total,Incidence61.total,List.map_cons,List.sum_cons,Int.natCast_add] at h ⊢
    rw [h]
    rw [here x hx]; simp only [Envelope62.extra,hole]
    cases d : D ⟨x,hx⟩ <;> cases t : vertical g x <;> simp [d,t] at dc ⊢ <;> omega

/-- The signed coefficient is 4 minus the number of 1-bits among the five free
directions. The last term counts the excess points D minus the actual holes. -/
theorem envelopeCap (g : Graph) (sq : NoQ8Square g) (D : Fin 128→Bool)
    (cov : Envelope62.Covers g D) (down : MonoRank61.Downset D) (i j : Fin 7) (ne : i≠j) (a b : Bool) :
    (Partition61.cell g i j a b : Int) ≤ 112+envelopePrice D i j a b+(excess g D i j a b : Int) := by
  let v:=points i j a b
  have row : ∀x∈v, total (outgoing i j x) (Partition61.beam g x) ≤
      (outgoing i j x).length+(outgoing i j x).length*(D (Envelope62.address x)).toNat := by
    intro x hx
    have h:=sum_le (outgoing i j x) (Partition61.beam g x)
      (fun _=>1+(D (Envelope62.address x)).toNat) (by
        intro k hk; obtain ⟨lx,lk,lb⟩:=geometry hx hk
        exact envelopeSlot sq cov down lx lk lb)
    rw [constT,Nat.mul_add,Nat.mul_one] at h;exact h
  have h:=sum_le v _ _ row
  rw [addT,slots i j ne a b] at h
  have f:=fill v g
  rw [show v.length=32 from tableSize i j ne a b] at f
  have e:=priceSum v i j ne g D cov (fun _ hx=>List.mem_range.mp (List.mem_filter.mp hx).1)
  rw [physicalSplit]; unfold envelopePrice excess
  dsimp only [v] at h f e;omega

end Quad62

