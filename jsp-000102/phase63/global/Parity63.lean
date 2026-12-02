import Lift62

namespace Parity63
open Full62 Lift62
set_option maxHeartbeats 8000000
set_option maxRecDepth 16000

abbrev Pair := Axis × Axis
def isFull (d : Nat) := (decide (d=6)).toNat
def extra : Nat → Nat |4=>1 |5=>3 |6=>6 |_=>0
def price : Nat → Nat
  |0=>678 |1=>480 |2=>282 |3=>144 |4=>54 |5=>0 |6=>0 |7=>90 |8=>354 |_=>0
def marked (g : Graph) (b : Bool) (p : Pair) (a c : Bool) :=
  total (cell (shore b) p a c) (h g)
def atPair (f : Bool→Bool→Nat) := f false false+f false true+f true false+f true true
def oddCount (g : Graph) (b : Bool) := total pairs (fun p=>atPair (fun a c=>marked g b p a c % 2))

private theorem split (l : List Nat) (p : Pair) (f : Nat→Nat) :
    atPair (fun a c=>total (cell l p a c) f)=total l f := by
  unfold atPair
  induction l with
  |nil=>rfl
  |cons x t ih=>
    cases b : x.testBit p.1.val <;> cases c : x.testBit p.2.val <;>
      simp [cell,List.filter_cons,b,c,total] at ih ⊢ <;> omega

private theorem twoOut (p : Pair) (hp : p∈pairs) :
    (axes.filter (fun i=>i != p.1 && i != p.2)).length=6 := by decide +revert +kernel

private theorem size (b : Bool) (p : Pair) (hp : p∈pairs) (a c : Bool) :
    (cell (shore b) p a c).length=32 := by decide +revert +kernel
private theorem shoreSize (b : Bool) : (shore b).length=128 := by decide +revert +kernel

private theorem localCap (v : Axis→Bool) (p : Pair) (hp : p∈pairs) : localDegree v p≤6 := by
  have z:=totalLe (axes.filter (fun i=>i != p.1 && i != p.2)) (fun i=>(v i).toNat) (fun _=>1)
    (fun _ _=>Bool.toNat_le _)
  rw [const,twoOut p hp] at z
  exact z

private theorem indicator (g : Graph) (x : Nat) (p : Pair) (hp : p∈pairs) :
    h g x≤isFull (localDegree (on g x) p) := by
  cases u : complete g x with
  |false=>simp [h,u]
  |true=>
    have same : localDegree (on g x) p=6 := by
      have t:=totalCong (axes.filter (fun i=>i != p.1 && i != p.2)) (fun i=>(on g x i).toNat)
        (fun _=>1) (by intro i hi;have v:=List.all_eq_true.mp u i (List.mem_filter.mp hi).1;simp [v])
      rw [const,twoOut p hp] at t
      exact t
    simp [h,u,same,isFull]

private theorem integerStep (s l c k t : Nat) (a : 4*s+2*c≤632+5*l)
    (residue : s+l=32+c+3*t) (hk : k≤c) :
    2*s+3*(k%2)+3*k≤316+4*l+2*c := by omega

/-- Strengthening of the six-face inequality in the physical graph, on a single signed face. -/
theorem sixPrice (g : Graph) (b : Bool) (six : SixBound g b) (p : Pair) (hp : p∈pairs) (a c : Bool) :
    let v:=cell (shore b) p a c
    let d:=fun x=>localDegree (on g x) p
    2*total v (fun x=>c3 (d x))+3*(marked g b p a c%2)+3*marked g b p a c
    ≤316+4*total v (fun x=>low (d x))+2*total v (fun x=>isFull (d x)) := by
  dsimp only
  let v:=cell (shore b) p a c
  let d:=fun x=>localDegree (on g x) p
  have ub:=six p hp a c
  change total v (fun x=>4*c3 (d x)+2*isFull (d x))≤632+5*total v (fun x=>low (d x)) at ub
  rw [add,scale,scale] at ub
  have tnum (i : Fin 7) : c3 i.val+low i.val=1+isFull i.val+3*extra i.val := by decide +revert +kernel
  have tt:=totalCong v (fun x=>c3 (d x)+low (d x))
    (fun x=>1+isFull (d x)+3*extra (d x)) (fun x _=>tnum ⟨d x,Nat.lt_succ_of_le (localCap _ p hp)⟩)
  rw [add,add,add,scale,const,size b p hp a c] at tt
  exact integerStep _ _ _ _ _ ub tt (totalLe v _ _ (fun x _=>indicator g x p hp))

private def digits (a b c d e f g h' : Bool) (i : Axis) := [a,b,c,d,e,f,g,h'][i.val]!
private def pointLaw (v : Axis→Bool) : Prop :=
  let d := degree v
  let lp := fun p=>localDegree v p
  price d+198*d+4*total pairs (fun p=>low (lp p))+2*total pairs (fun p=>isFull (lp p))=
  790+2*total pairs (fun p=>c3 (lp p))+84*(axes.all v).toNat
private instance (v : Axis→Bool) : Decidable (pointLaw v) := inferInstanceAs (Decidable (_=_))
private theorem table (a b c d e f g h' : Bool) : pointLaw (digits a b c d e f g h') := by
  decide +revert +kernel
private theorem point (v : Axis→Bool) : pointLaw v := by
  have options (i : Axis) : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 := by decide +revert +kernel
  have eq : v=digits (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) := by
    funext i;rcases options i with h|h|h|h|h|h|h|h <;> subst i <;> rfl
  exact eq ▸ table _ _ _ _ _ _ _ _

theorem graphPrice (g : Graph) (b : Bool) (edges : total (shore b) (deg g)=683) (six : SixBound g b) :
    total (shore b) (fun x=>price (deg g x))+3*oddCount g b≤1278 := by
  let S (x : Nat) (p : Pair) := c3 (localDegree (on g x) p)
  let C (x : Nat) (p : Pair) := isFull (localDegree (on g x) p)
  let L (x : Nat) (p : Pair) := low (localDegree (on g x) p)
  let H (p : Pair) := atPair (fun a c=>marked g b p a c%2)
  have board (p : Pair) (hp : p∈pairs) :
      2*total (shore b) (fun x=>S x p)+3*H p+3*total (shore b) (h g) ≤
      1264+4*total (shore b) (fun x=>L x p)+2*total (shore b) (fun x=>C x p) := by
    have h0:=sixPrice g b six p hp false false;have h1:=sixPrice g b six p hp false true
    have h2:=sixPrice g b six p hp true false;have h3:=sixPrice g b six p hp true true
    have t0:=split (shore b) p (fun x=>S x p);have t1:=split (shore b) p (fun x=>L x p)
    have t2:=split (shore b) p (fun x=>C x p);have t3:=split (shore b) p (h g)
    dsimp only [S,L,C,H,atPair,marked] at *
    omega
  have totalCap:=totalLe pairs _ _ board
  rw [add,add,add,add,scale,scale,scale,scale,const,const] at totalCap
  have count : pairs.length=28 := by decide
  rw [count,scale,swapTotals,swapTotals pairs (shore b),swapTotals pairs (shore b)] at totalCap
  have per:=totalCong (shore b)
    (fun x=>price (deg g x)+198*deg g x+4*total pairs (L x)+2*total pairs (C x))
    (fun x=>790+2*total pairs (S x)+84*h g x) (fun x _=>point (on g x))
  rw [add,add,add,add,add,scale,scale,scale,scale,scale,const,edges] at per
  rw [shoreSize] at per
  change 2*total (shore b) (fun y=>total pairs (S y)) + 3*total pairs H + 3*(28*total (shore b) (h g))
    ≤ 28*1264+4*total (shore b) (fun y=>total pairs (L y))+2*total (shore b) (fun y=>total pairs (C y)) at totalCap
  change total (shore b) (fun x=>price (deg g x))+3*total pairs H≤1278
  omega

#print axioms sixPrice
#print axioms graphPrice
end Parity63
