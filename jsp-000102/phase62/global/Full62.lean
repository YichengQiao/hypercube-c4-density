import Std

namespace Full62

set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
abbrev Axis := Fin 8
abbrev Graph := Nat → Bool
def axes := List.finRange 8
def step (x : Nat) (a : Axis) := x ^^^ 2^a.val
def addr (x : Nat) (a : Axis) := 8*min x (step x a)+a.val
def on (g : Graph) (x : Nat) (a : Axis) := g (addr x a)
def free (g : Graph) : Prop := ∀ x<256, ∀ i j : Axis, i≠j →
  ¬(on g x i=true ∧ on g x j=true ∧ on g (step x i) j=true ∧ on g (step x j) i=true)
def total (xs : List α) (f : α→Nat) := (xs.map f).sum
def deg (g : Graph) (x : Nat) := total axes fun i=>(on g x i).toNat
def complete (g : Graph) (x : Nat) := axes.all (on g x)
def h (g : Graph) (x : Nat) := (complete g x).toNat
def deficit (g : Graph) (x : Nat) := 5-deg g x
def parity (x : Nat) := axes.foldl (fun b i=>b.xor (x.testBit i.val)) false
def shore (b : Bool) := (List.range 256).filter fun x=>parity x == b

theorem totalCong (l : List α) (f g : α→Nat) (eq : ∀ x∈l,f x=g x) :
    total l f=total l g := congrArg List.sum (List.map_congr_left eq)
theorem totalLe (l : List α) (f g : α→Nat) (le : ∀ x∈l,f x≤g x) :
    total l f≤total l g := by
  induction l with
  | nil=>exact Nat.le_refl _
  | cons x xs ih=>
    have a:=le x (by simp); have b:=ih (fun r hr=>le r (by simp [hr]))
    change f x+total xs f≤g x+total xs g
    omega
theorem add (l : List α) (f g : α→Nat) :
    total l (fun x=>f x+g x)=total l f+total l g := by
  induction l with
  | nil=>rfl
  | cons x xs ih=>simp only [total,List.map_cons,List.sum_cons] at ih ⊢;omega
theorem scale (l : List α) (a : Nat) (f : α→Nat) :
    total l (fun x=>a*f x)=a*total l f := by
  induction l with
  | nil=>simp [total]
  | cons x xs ih=>simp only [total,List.map_cons,List.sum_cons,Nat.mul_add] at ih ⊢;omega
theorem const (l : List α) (a : Nat) : total l (fun _=>a)=l.length*a := by
  induction l with
  | nil=>simp [total]
  | cons x xs ih=>simp only [total,List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul] at ih ⊢;omega
theorem swapTotals (l : List α) (m : List β) (f : α→β→Nat) :
    total l (fun x=>total m (f x))=total m (fun y=>total l (fun x=>f x y)) := by
  induction l with
  | nil=>change 0=total m (fun _=>0);simp [const]
  | cons a t ih=>
    change total m (f a)+total t _=total m (fun y=> f a y+total t (fun x=>f x y))
    rw [add,ih]

private theorem axesMem (i : Axis) : i∈axes := by decide +revert +kernel
theorem axesLen : axes.length=8 := by decide
private theorem bounded {x : Nat} {b : Bool} (hx : x∈shore b) : x<256 :=
  List.mem_range.mp (List.mem_filter.mp hx).1
private theorem flipFlip (x : Nat) (i : Axis) : step (step x i) i=x := by simp [step,Nat.xor_assoc]
theorem same (g : Graph) (x : Nat) (i : Axis) : on g (step x i) i=on g x i := by
  simp only [on,addr,flipFlip,Nat.min_comm (step x i) x]

private theorem present (g : Graph) (x : Nat) (hg : complete g x=true) (i : Axis) :
    on g x i=true := List.all_eq_true.mp hg i (axesMem i)
def pairs : List (Axis×Axis) := axes.flatMap fun i=> (axes.filter fun j=>i<j).map fun j=>(i,j)
private theorem pairNe (ij : Axis×Axis) (hh : ij∈pairs) : ij.1≠ij.2 := by decide +revert +kernel

private theorem decompose (f : Axis→Axis→Nat) :
    total axes (fun i=>total axes (f i))=
    total axes (fun i=>f i i)+total pairs (fun ij=>f ij.1 ij.2+f ij.2 ij.1) := by
  have ax : axes=[0,1,2,3,4,5,6,7] := by decide
  have ps : pairs=[(0,1),(0,2),(0,3),(0,4),(0,5),(0,6),(0,7),(1,2),(1,3),(1,4),(1,5),(1,6),(1,7),(2,3),(2,4),(2,5),(2,6),(2,7),(3,4),(3,5),(3,6),(3,7),(4,5),(4,6),(4,7),(5,6),(5,7),(6,7)] := by decide
  simp only [ax,ps,total,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
  omega

theorem neighborBudget (g : Graph) (sq : free g) (x : Nat) (hx : x<256) (full : complete g x=true) :
    total axes (fun i=>deg g (step x i))≤36 := by
  let a (i j : Axis) := (on g (step x i) j).toNat
  have diag := totalLe axes (fun i=>a i i) (fun _=>1) (fun _ _ => Bool.toNat_le _)
  have cap (ij : Axis×Axis) (hm : ij∈pairs) : a ij.1 ij.2+a ij.2 ij.1≤1 := by
    have hc := sq x hx ij.1 ij.2 (pairNe ij hm)
    have l:=present g x full ij.1;have r:=present g x full ij.2
    cases h1 : on g (step x ij.1) ij.2 <;> cases h2 : on g (step x ij.2) ij.1 <;>
      simp_all [a]
  have b:=totalLe pairs _ (fun _=>1) cap
  have num : pairs.length=28 := by decide
  rw [const,axesLen] at diag;rw [const,num] at b
  change total axes (fun i=>total axes (a i))≤36
  rw [decompose];omega

theorem no_shared_neighbor (g : Graph) (sq : free g) (x : Nat) (hx : x<256) (i j : Axis) (ne : i≠j)
    (left : complete g (step x i)=true) (right : complete g (step x j)=true) : False := by
  exact sq x hx i j ne ⟨same g x i ▸ present g _ left i,same g x j ▸ present g _ right j,
    present g _ left j,present g _ right i⟩

theorem one (g : Graph) (sq : free g) (x : Nat) (hx : x<256) :
    total axes (fun i=>h g (step x i))≤1 := by
  by_cases existsH : ∃ i : Axis,complete g (step x i)=true
  · obtain ⟨i,hi⟩:=existsH
    have eq:=totalCong axes (fun j=>h g (step x j)) (fun j=>(decide (j=i)).toNat) (by
      intro j _
      by_cases e : j=i
      · simp [h,e,hi]
      · have hf : complete g (step x j)=false :=
          Bool.eq_false_iff.mpr (fun hh=>no_shared_neighbor g sq x hx j i e hh hi)
        simp [h,e,hf])
    have single (j : Axis) : total axes (fun k=>(decide (k=j)).toNat)=1 := by decide +revert +kernel
    rw [eq,single]; exact Nat.le_refl _
  · have eq:=totalCong axes (fun j=>h g (step x j)) (fun _=>0) (by
      intro j _;have hz : complete g (step x j)=false := Bool.eq_false_iff.mpr (fun w=>existsH ⟨j,w⟩)
      simp [h,hz])
    rw [eq,const];omega

theorem fullDeg (g : Graph) (x : Nat) (yes : complete g x=true) : deg g x=8 := by
  have eq:=totalCong axes (fun i=>(on g x i).toNat) (fun _=>1) (fun i _ => by simp [present g x yes i])
  simpa [deg,const,axesLen] using eq

private theorem point (g : Graph) (x : Nat) : 5+3*h g x ≤ deg g x+deficit g x := by
  cases hx : complete g x with
  | false => simp [h,hx,deficit];omega
  | true => simp [h,hx,deficit,fullDeg g x hx]

private theorem localCharge (g : Graph) (sq : free g) (x : Nat) (hx : x<256) (root : complete g x=true) :
    4+3*total axes (fun i=>h g (step x i))≤total axes (fun i=>deficit g (step x i)) := by
  have b:=neighborBudget g sq x hx root
  have z:=totalLe axes (fun i=>5+3*h g (step x i))
    (fun i=>deg g (step x i)+deficit g (step x i)) (fun i _=>point g (step x i))
  rw [add,add,scale,const,axesLen] at z
  omega

private theorem permTotal {l r : List α} (f : α→Nat) (p : l.Perm r) : total l f=total r f := by
  induction p with
  | nil=>rfl
  | cons a _ ih=>exact congrArg (fun u=>f a+u) ih
  | swap a b l=>change f b+(f a+_) = f a+(f b+_);omega
  | trans _ _ a b=>exact a.trans b

private def radix : Nat → List Nat → List Nat
  |0,l=>l
  |k+1,l=>radix k (l.filter (fun x=>x.testBit k))++radix k (l.filter (fun x=> !x.testBit k))
private theorem radixPerm (n : Nat) (l : List Nat) : (radix n l).Perm l := by
  induction n generalizing l with
  |zero=>exact .rfl
  |succ k ih=>exact ((ih _).append (ih _)).trans (List.filter_append_perm _ _)

private theorem across (b : Bool) (i : Axis) :
    ((shore b).map (fun x=>step x i)).Perm (shore (!b)) := by
  let l:=(shore b).map (fun x=>step x i)
  let r:=shore (!b)
  have eq : radix 8 l=radix 8 r := by
    dsimp only [l,r]; decide +revert +kernel
  have u:=radixPerm 8 l
  have v:=radixPerm 8 r
  exact u.symm.trans (eq ▸ v)

theorem along (f : Nat→Nat) (b : Bool) (i : Axis) :
    total (shore b) (fun x=>f (step x i))=total (shore (!b)) f := by
  simpa only [total,List.map_map,Function.comp_def] using permTotal f (across b i)

private theorem transport (f : Nat→Nat→Nat) (b : Bool) :
    total (shore b) (fun x=>total axes (fun i=>f x (step x i))) =
    total (shore (!b)) (fun y=>total axes (fun i=>f (step y i) y)) := by
  rw [swapTotals,swapTotals (shore (!b))]
  apply totalCong; intro i _
  have t:=permTotal (fun y=>f (step y i) y) (across b i)
  simpa only [total,List.map_map,Function.comp_def,flipFlip] using t

def fullCount (g : Graph) (b : Bool) := total (shore b) (h g)
def fullPairs (g : Graph) (b : Bool) :=
  total (shore b) fun x=>h g x * total axes (fun i=>h g (step x i))

private theorem rightScale (l : List α) (a : Nat) (f : α→Nat) :
    total l (fun x=>f x*a)=(total l f)*a := by simpa only [Nat.mul_comm] using scale l a f

theorem samePairs (g : Graph) (b : Bool) : fullPairs g b=fullPairs g (!b) := by
  unfold fullPairs
  simp only [← scale]
  have t:=transport (fun x y=>h g x*h g y) b
  simpa only [Nat.mul_comm] using t

theorem disjointCharge (g : Graph) (sq : free g) (b : Bool) :
    4*fullCount g b + 3*fullPairs g b ≤ total (shore (!b)) (deficit g) := by
  have z:=totalLe (shore b)
    (fun x=>4*h g x+3*(h g x*total axes (fun i=>h g (step x i))))
    (fun x=>total axes (fun i=>h g x*deficit g (step x i))) (by
      intro x hx
      dsimp only
      rw [scale]
      cases hl : complete g x with
      | false=>simp [h,hl]
      | true=>simpa [h,hl] using localCharge g sq x (bounded hx) hl)
  rw [add,scale,scale,transport (fun x y=>h g x*deficit g y) b] at z
  apply Nat.le_trans z
  apply totalLe
  intro y hy
  rw [rightScale]
  simpa using Nat.mul_le_mul_right (deficit g y) (one g sq y (bounded hy))

def cost (d : Nat) : Nat :=
  match d with
  |0=>735 |1=>534 |2=>333 |3=>177 |4=>66 |5=>0 |6=>0 |7=>105 |8=>345 |_=>0

private theorem costPoint (g : Graph) (x : Nat) :
    345*h g x+66*deficit g x ≤ cost (deg g x) := by
  cases he : complete g x with
  | true=>simp [h,he,fullDeg g x he,deficit,cost]
  | false=>
    have hdeg:=totalLe axes (fun i=>(on g x i).toNat) (fun _=>1) (fun _ _=>Bool.toNat_le _)
    rw [const,axesLen] at hdeg
    let d : Fin 9:=⟨deg g x,by change deg g x≤8 at hdeg;omega⟩
    have num (i : Fin 9) : 66*(5-i.val)≤cost i.val := by decide +revert +kernel
    simpa [h,he,deficit,d] using num d

/-- The one-sided six-face inequality of Zhou et al. after summing over Q8. -/
def budget (g : Graph) (b : Bool) := total (shore b) (fun x=>cost (deg g x))≤1149

theorem side (g : Graph) (sq : free g) (b : Bool) (hf : budget g b) :
    345*fullCount g b+264*fullCount g (!b)+198*fullPairs g (!b)≤1149 := by
  have a:=disjointCharge g sq (!b)
  simp only [Bool.not_not] at a
  have c:=totalLe (shore b) _ _ (fun x _=>costPoint g x)
  rw [add,scale,scale] at c
  unfold budget at hf
  unfold fullCount at *
  omega

theorem atMostThree (g : Graph) (sq : free g) (hc : ∀b,budget g b) :
    fullCount g false+fullCount g true≤3 ∧
    (fullCount g false+fullCount g true=3 → fullPairs g false=0) := by
  have a:=side g sq false (hc false);have b:=side g sq true (hc true)
  have e:=samePairs g false
  simp only [Bool.not_false,Bool.not_true] at a b e
  omega

theorem full_iff_degree_eight (g : Graph) (x : Nat) : complete g x=true ↔ deg g x=8 := by
  refine ⟨fullDeg g x,?_⟩
  intro hd
  apply List.all_eq_true.mpr
  intro i _
  cases h0 : on g x i with
  | true=>rfl
  | false=>
    have bd:=totalLe axes (fun j=>(on g x j).toNat) (fun j=>(decide (j≠i)).toNat) (by
      intro j _;by_cases hj : j=i
      · simp [hj,h0]
      · simpa [hj] using Bool.toNat_le (on g x j))
    have n (j : Axis) : total axes (fun k=>(decide (k≠j)).toNat)=7 := by decide +revert +kernel
    rw [n] at bd;change deg g x≤7 at bd;omega

#print axioms full_iff_degree_eight
#print axioms disjointCharge
#print axioms atMostThree

#print axioms neighborBudget
#print axioms one
end Full62
