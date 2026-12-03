import Parity63
namespace Matching64
open Full62 Lift62 Parity63
set_option maxRecDepth 22000
set_option maxHeartbeats 9000000

abbrev Field := Pair → Bool → Bool → Nat
def tally (f : Field) := total pairs (fun p=>atPair (f p))
def faceTotal (g : Graph) (side : Bool) (charge : Nat→Nat) : Field := fun p a b=>
  total (cell (shore side) p a b) (fun x=>charge (localDegree (on g x) p))
def contact (g : Graph) (side : Bool) : Field := fun p a b=>
  let k:=marked g side p a b; let c:=faceTotal g side isFull p a b
  (decide (k%2=1 ∧ k<c)).toNat
private theorem capDegree (v : Axis→Bool) (p : Pair) (hp : p∈pairs) :
    localDegree v p≤6 := by
  have size (q : Pair) (h : q∈pairs) : (axes.filter (fun i=>i != q.1 && i != q.2)).length=6 := by
    decide +revert +kernel
  have h:=totalLe (axes.filter (fun i=>i != p.1 && i != p.2)) (fun i=>(v i).toNat)
      (fun _=>1) (fun _ _=>Bool.toNat_le _)
  rw [const,size _ hp] at h;exact h
private theorem cellSize (b : Bool) (p : Pair) (hp : p∈pairs) (a c : Bool) :
    (cell (shore b) p a c).length=32 := by decide +revert +kernel
private theorem countAll (g : Graph) (side : Bool) (p : Pair) (hp : p∈pairs) (a b : Bool) :
    marked g side p a b ≤ faceTotal g side isFull p a b := by
  apply totalLe
  intro x _
  cases hc : complete g x with
  |false=>simp [h,hc]
  |true=>
    have size (q : Pair) (hq : q∈pairs) : (axes.filter (fun i=> i != q.1 && i != q.2)).length=6 := by
      decide +revert +kernel
    have e:=totalCong (axes.filter (fun i=>i != p.1 && i != p.2))
      (fun i=>(on g x i).toNat) (fun _=>1) (by
        intro i hi;have r:=List.all_eq_true.mp hc i (List.mem_filter.mp hi).1;simp [r])
    rw [const,size _ hp] at e
    have v : localDegree (on g x) p=6 :=e
    simp [h,hc,isFull,v]

private theorem price (g : Graph) (side : Bool) (six : SixBound g side) (p : Pair) (hp : p∈pairs) (a b : Bool) :
    2*faceTotal g side c3 p a b + faceTotal g side isFull p a b + 3*(marked g side p a b % 2) ≤
    316+4*faceTotal g side low p a b+3*contact g side p a b := by
  let l:=cell (shore side) p a b
  let d:=fun x=>localDegree (on g x) p
  have z:=six p hp a b
  change total l (fun x=>4*c3 (d x)+2*isFull (d x)) ≤ 632+5*total l (fun x=>low (d x)) at z
  rw [add,scale,scale] at z
  have point (i : Fin 7) : c3 i.val+low i.val=1+isFull i.val+3*extra i.val := by decide +revert +kernel
  have res:=totalCong l (fun x=>c3 (d x)+low (d x))
    (fun x=>1+isFull (d x)+3*extra (d x)) (fun x _=>point ⟨_,Nat.lt_succ_of_le (capDegree _ _ hp)⟩)
  rw [add,add,add,const,scale,cellSize side p hp] at res
  have hk:=countAll g side p hp a b
  change marked g side p a b ≤total l (fun x=>isFull (d x)) at hk
  by_cases pos:marked g side p a b % 2=1 ∧ marked g side p a b < faceTotal g side isFull p a b
  · simp [contact,pos]
    change 2*total l (fun x=>c3 (d x))+total l (fun x=>isFull (d x))≤316+4*total l (fun x=>low (d x));omega
  · simp [contact,pos]
    unfold faceTotal at pos ⊢;change 2*total l (fun x=>c3 (d x))+total l (fun x=>isFull (d x))+3*(marked g side p a b%2)≤316+4*total l (fun x=>low (d x))
    change ¬(marked g side p a b %2=1 ∧ marked g side p a b<total l (fun x=>isFull (d x))) at pos
    omega

private theorem tallyAdd (f h : Field) : tally (fun p a b=>f p a b+h p a b)=tally f+tally h := by
  unfold tally
  rw [←add]
  apply totalCong;intro p _;dsimp only [atPair];omega
private theorem tallyScale (u : Nat) (f : Field) : tally (fun p a b=>u*f p a b)=u*tally f := by
  unfold tally
  rw [←scale]
  apply totalCong;intro p _;simp [atPair,Nat.mul_add]
private theorem tallyConst (u : Nat) : tally (fun _ _ _=>u)=112*u := by
  have pp : pairs.length=28:=by decide
  change total pairs (fun _=>u+u+u+u)=112*u
  rw [const,pp];omega
private theorem tallyLe (f h : Field) (le : ∀p∈pairs,∀a b,f p a b≤h p a b) : tally f≤tally h := by
  apply totalLe;intro p hp
  have a:=le p hp false false;have b:=le p hp false true;have c:=le p hp true false;have d:=le p hp true true
  dsimp only [atPair];omega

/-- Physical marked-face inequality in any eight-cube graph satisfying the one-shore six-face bounds. -/
theorem markedFaces (g : Graph) (b : Bool) (six : SixBound g b) :
    2*tally (faceTotal g b c3)+tally (faceTotal g b isFull)+3*oddCount g b ≤
      35392+4*tally (faceTotal g b low)+3*tally (contact g b) := by
  have all:=tallyLe _ _ (price g b six)
  rw [tallyAdd,tallyAdd,tallyScale,tallyScale,tallyAdd,tallyAdd,tallyConst,tallyScale,tallyScale] at all
  exact all

private theorem collection (l : List Nat) (p : Pair) (f : Nat→Nat) :
    atPair (fun a b=>total (cell l p a b) f)=total l f := by
  unfold atPair
  induction l with
  |nil=>rfl
  |cons x t ih=>
    cases a : x.testBit p.1.val <;> cases b : x.testBit p.2.val <;>
      simp [cell,List.filter_cons,a,b,total] at ih ⊢ <;> omega

def globalCharge (w : Nat→Nat) (d : Nat) :=
  if d=4 then 6*w 2+16*w 3+6*w 4
  else if d=5 then 10*w 3+15*w 4+3*w 5
  else if d=6 then 15*w 4+12*w 5+w 6
  else if d=8 then 28*w 6 else 0
private def data (b0 b1 b2 b3 b4 b5 b6 b7 : Bool) (i : Axis) :=
  [b0,b1,b2,b3,b4,b5,b6,b7][i.val]!
private def state (v : Axis→Bool) (w : Nat→Nat) :=
  degree v=4 ∨ degree v=5 ∨ degree v=6 ∨ degree v=8 →
    total pairs (fun p=>w (localDegree v p))=globalCharge w (degree v)
private instance (v : Axis→Bool) (w : Nat→Nat) : Decidable (state v w) := by unfold state;infer_instance
private theorem oneState (v : Axis→Bool) (w : Nat→Nat) (tag : w=c3 ∨ w=isFull ∨ w=low) : state v w := by
  have finite (a b c d e f g h : Bool) : state (data a b c d e f g h) c3 ∧
      state (data a b c d e f g h) isFull ∧ state (data a b c d e f g h) low := by decide +revert +kernel
  have options (i : Axis) : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7:=by decide +revert +kernel
  have vv : v=data (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7):=by
    funext i;rcases options i with h|h|h|h|h|h|h|h <;> subst i <;> rfl
  rw [vv];obtain rfl|rfl|rfl:=tag
  · exact (finite _ _ _ _ _ _ _ _).1
  · exact (finite _ _ _ _ _ _ _ _).2.1
  · exact (finite _ _ _ _ _ _ _ _).2.2

def hist (g : Graph) (b : Bool) (d : Nat) := total (shore b) (fun x=>(decide (deg g x=d)).toNat)

theorem evaluate (g : Graph) (b : Bool) (w : Nat→Nat) (tag : w=c3 ∨ w=isFull ∨ w=low)
    (ds : ∀x∈shore b,deg g x=4 ∨ deg g x=5 ∨ deg g x=6 ∨ deg g x=8) :
    tally (faceTotal g b w)=globalCharge w 4*hist g b 4+globalCharge w 5*hist g b 5+
        globalCharge w 6*hist g b 6+globalCharge w 8*hist g b 8 := by
  have trans (p : Pair) := collection (shore b) p (fun x=>w (localDegree (on g x) p))
  have z:=totalCong pairs _ _ (fun p _=>trans p);rw [swapTotals] at z
  change tally (faceTotal g b w)=_ at z
  have bound (x : Nat) (hx : x∈shore b) : total pairs (fun p=>w (localDegree (on g x) p))=
      globalCharge w 4*(decide (deg g x=4)).toNat+globalCharge w 5*(decide (deg g x=5)).toNat+
      globalCharge w 6*(decide (deg g x=6)).toNat+globalCharge w 8*(decide (deg g x=8)).toNat := by
    have t:=oneState (on g x) w tag (ds x hx)
    change total pairs (fun p=>w (localDegree (on g x) p))=globalCharge w (deg g x) at t
    rcases ds x hx with eq|eq|eq|eq <;> rw [eq] at t ⊢ <;> simpa using t
  have h:=totalCong (shore b) _ _ bound
  rw [add,add,add,scale,scale,scale,scale] at h
  exact z.trans h

/-- At least 33 distinct signed six-faces contain an odd number of global roots
and at least one additional faceTotal full vertex, from the actual shore-degree histogram. -/
theorem rare (g : Graph) (b : Bool) (six : SixBound g b)
    (ds : ∀x∈shore b,deg g x=4 ∨ deg g x=5 ∨ deg g x=6 ∨ deg g x=8)
    (h4 : hist g b 4=1) (h5 : hist g b 5=89) (h6 : hist g b 6=35) (h8 : hist g b 8=3)
    (odd : oddCount g b=52) : 33≤tally (contact g b) := by
  have cap:=markedFaces g b six
  rw [evaluate g b c3 (.inl rfl) ds,evaluate g b isFull (.inr (.inl rfl)) ds,
      evaluate g b low (.inr (.inr rfl)) ds,h4,h5,h6,h8,odd] at cap
  simp [globalCharge,c3,isFull,low] at cap;omega
#print axioms markedFaces
#print axioms evaluate
#print axioms rare

/-- A signed face contributes when it has both a local low vertex and an odd number of global roots. -/
def markLow (g : Graph) (b : Bool) : Field := fun p a c=> (marked g b p a c%2)*faceTotal g b low p a c

private theorem permSum (xs ys : List Nat) (eq : xs.Perm ys) : xs.sum=ys.sum := by
  induction eq with
  | nil=>rfl
  | cons x _ ih=>simp [ih]
  | swap x y t=>simp only [List.sum_cons];omega
  | trans _ _ ih jh=>exact ih.trans jh
private theorem appendSum (xs ys : List Nat) : (xs++ys).sum=xs.sum+ys.sum := by
  induction xs with
  | nil=> simp
  | cons x xs ih=>simp only [List.cons_append,List.sum_cons,ih];omega

theorem lost (v : Axis→Bool) (p : Pair) (hp : p∈pairs) :
    localDegree v p + (v p.1).toNat + (v p.2).toNat=degree v := by
  let kept:=axes.filter (fun a=>a != p.1 && a != p.2)
  have perm (q : Pair) (mem : q∈pairs) : ((axes.filter (fun a=>a != q.1 && a != q.2))++[q.1,q.2]).Perm axes := by
    decide +revert +kernel
  have eq:=permSum _ _ ((perm p hp).map (fun i=>(v i).toNat))
  simpa [kept,localDegree,degree,total,List.map_append,appendSum,Nat.add_assoc] using eq

theorem lowSide (g : Graph) (b : Bool) (ds : ∀x∈shore b,deg g x=4 ∨ deg g x=5 ∨ deg g x=6 ∨ deg g x=8)
    (h4 : hist g b 4=1) (p : Pair) (hp : p∈pairs) (a c : Bool) : faceTotal g b low p a c≤1 := by
  let ss:=cell (shore b) p a c
  have h:=totalLe ss (fun x=>low (localDegree (on g x) p)) (fun x=>(decide (deg g x=4)).toNat) (by
    intro x hx
    have real:=ds x (List.mem_filter.mp hx).1
    have t:=lost (on g x) p hp
    change localDegree (on g x) p+_+_=deg g x at t
    have one:=Bool.toNat_le (on g x p.1);have two:=Bool.toNat_le (on g x p.2)
    by_cases lowVal: localDegree (on g x) p≤2
    · have e : deg g x=4 := by omega
      simp [low,lowVal,e]
    · simp [low,lowVal])
  have coll:=collection (shore b) p (fun x=>(decide (deg g x=4)).toNat)
  change _=hist g b 4 at coll
  rw [h4] at coll
  dsimp only [atPair] at coll
  change total (cell (shore b) p a c) _ ≤1
  dsimp only [ss] at h;cases a <;> cases c <;> omega

private theorem numeric (s l c k t : Nat) (h : 4*s+2*c≤632+5*l)
    (hd : s+l=32+c+3*t) (lk : k≤c) (hl : l≤1) :
    2*s+c+3*(k%2)+6*l+3*k≤316+4*l+3*c+6*((k%2)*l) := by
  by_cases zero:l=0
  · rw [zero];simp;omega
  · have e:l=1:=by omega
    rw [e];simp;omega

private theorem lowPrice (g : Graph) (b : Bool) (six : SixBound g b)
    (ds : ∀x∈shore b,deg g x=4 ∨ deg g x=5 ∨ deg g x=6 ∨ deg g x=8) (h4 : hist g b 4=1)
    (p : Pair) (hp : p∈pairs) (a c : Bool) :
    2*faceTotal g b c3 p a c+faceTotal g b isFull p a c+3*(marked g b p a c%2)+
      6*faceTotal g b low p a c+3*marked g b p a c ≤
      316+4*faceTotal g b low p a c+3*faceTotal g b isFull p a c+6*markLow g b p a c := by
  let l:=cell (shore b) p a c
  let d:=fun x=>localDegree (on g x) p
  have z:=six p hp a c
  change total l (fun x=>4*c3 (d x)+2*isFull (d x)) ≤ 632+5*total l (fun x=>low (d x)) at z
  rw [add,scale,scale] at z
  have point (i : Fin 7) : c3 i.val+low i.val=1+isFull i.val+3*extra i.val := by decide +revert +kernel
  have res:=totalCong l (fun x=>c3 (d x)+low (d x))
    (fun x=>1+isFull (d x)+3*extra (d x)) (fun x _=>point ⟨_,Nat.lt_succ_of_le (capDegree _ _ hp)⟩)
  rw [add,add,add,const,scale,cellSize b p hp] at res
  exact numeric _ _ _ _ _ z res (countAll g b p hp a c) (lowSide g b ds h4 p hp a c)

theorem markedTotal (g : Graph) (b : Bool) : tally (marked g b)=28*fullCount g b := by
  have eq:=totalCong pairs (fun p=>atPair (marked g b p)) (fun _=>fullCount g b)
    (by intro p _;exact collection _ p _)
  have sz:pairs.length=28:=by decide
  rw [const,sz] at eq;exact eq

theorem rareFive (g : Graph) (b : Bool) (six : SixBound g b)
    (ds : ∀x∈shore b,deg g x=4 ∨ deg g x=5 ∨ deg g x=6 ∨ deg g x=8)
    (h4 : hist g b 4=1) (h5 : hist g b 5=89) (h6 : hist g b 6=35) (h8 : hist g b 8=3)
    (odd : oddCount g b=52) : 5≤tally (markLow g b) := by
  have tot:=tallyLe _ _ (lowPrice g b six ds h4)
  repeat rw [tallyAdd] at tot
  repeat rw [tallyScale] at tot
  rw [tallyConst,markedTotal] at tot
  have markedEq:tally (fun p a z=>marked g b p a z%2)=oddCount g b:=rfl
  have fullEq : fullCount g b=hist g b 8 := by
    apply totalCong;intro x _
    cases hh:complete g x with
    |true=>simp [h,hh,fullDeg g x hh]
    |false=>have no:deg g x≠8:=by intro e;have other:complete g x=true:=(full_iff_degree_eight g x).mpr e;simp_all
            simp [h,hh,no]
  rw [markedEq,evaluate g b c3 (.inl rfl) ds,evaluate g b isFull (.inr (.inl rfl)) ds,
      evaluate g b low (.inr (.inr rfl)) ds,fullEq,h4,h5,h6,h8,odd] at tot
  simp [globalCharge,c3,isFull,low] at tot;omega
#print axioms lost
#print axioms rareFive
end Matching64
