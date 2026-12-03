import Dense64
import Parity63

namespace Charge65
open Full62 Lift62 Parity63

set_option maxRecDepth 20000
set_option maxHeartbeats 16000000

def localD (r v j : Nat) := ((List.range 7).filter
  (fun k=> k != j && Dense64.atEdge r v k)).length
def vertexSet (j : Nat) (b p : Bool) := (List.range 128).filter
  (fun v=>(v.testBit j==b) && (parity v==p))
def score (r j : Nat) (b p : Bool) :=
  let vs:=vertexSet j b p
  let get := fun f=>total vs (fun v=>f (localD r v j))
  (316 + 4*get low + 2*get isFull) - 2*get c3
def facetScore (r : Nat) (p : Bool) := total (List.range 7) (fun j=>score r j false p+score r j true p)

theorem rows : ∀r : Fin 20, (∀x : Fin 128, ((List.range 7).filter
    (fun k=>Dense64.atEdge r.val x.val k)).length≤6) ∧ ∀p : Bool,
    facetScore r.val p= (if r.val=0 ∨ r.val=9 then 108 else if r.val≤4 then 126 else 144) := by
  native_decide

abbrev Charge := Pair→Bool→Bool→Nat

def paid (g : Graph) (side : Bool) (bonus : Charge) := ∀p∈pairs,∀a b,
  let vs:=cell (shore side) p a b
  let get := fun f=>total vs (fun x=>f (localDegree (on g x) p))
  2*get c3+3*(marked g side p a b%2)+3*marked g side p a b+bonus p a b ≤
    316+4*get low+2*get isFull

private theorem shLen (b : Bool) : (shore b).length=128 := by decide +revert +kernel

private theorem split (l : List Nat) (p : Pair) (f : Nat→Nat) :
    atPair (fun a c=>total (cell l p a c) f)=total l f := by
  unfold atPair
  induction l with
  |nil=>rfl
  |cons x t ih=>
    cases a : x.testBit p.1.val <;> cases b : x.testBit p.2.val <;>
      simp [cell,List.filter_cons,a,b,total] at ih ⊢ <;> omega

private def mask (a b c d e f g h' : Bool) (i : Axis) := [a,b,c,d,e,f,g,h'][i.val]!
private def law (v : Axis→Bool) : Prop :=
  let lp:=fun p=>localDegree v p
  price (degree v)+198*degree v+4*total pairs (fun p=>low (lp p))+2*total pairs (fun p=>isFull (lp p))=
  790+2*total pairs (fun p=>c3 (lp p))+84*(axes.all v).toNat
private instance (v : Axis→Bool) : Decidable (law v) := inferInstanceAs (Decidable (_=_))
private theorem byMask (a b c d e f g h' : Bool) : law (mask a b c d e f g h') := by
  decide +revert +kernel
private theorem allStars (v : Axis→Bool) : law v := by
  have opts (i : Axis) : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 := by decide +revert +kernel
  have eq : v=mask (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) := by
    funext i;rcases opts i with h|h|h|h|h|h|h|h <;> subst i <;> rfl
  exact eq ▸ byMask _ _ _ _ _ _ _ _

/-- Extra nonnegative slack supported on any set of signed faces can be charged once. -/
theorem debit (g : Graph) (b : Bool) (edges : total (shore b) (deg g)=683)
    (bonus : Charge) (hb : paid g b bonus) :
    total (shore b) (fun x=>price (deg g x))+3*oddCount g b+total pairs (fun p=>atPair (bonus p))≤1278 := by
  let S (x : Nat) (p : Pair) := c3 (localDegree (on g x) p)
  let C (x : Nat) (p : Pair) := isFull (localDegree (on g x) p)
  let L (x : Nat) (p : Pair) := low (localDegree (on g x) p)
  let H (p : Pair) := atPair (fun a c=>marked g b p a c%2)
  have board (p : Pair) (hp : p∈pairs) :
      2*total (shore b) (fun x=>S x p)+3*H p+3*total (shore b) (h g)+atPair (bonus p) ≤
      1264+4*total (shore b) (fun x=>L x p)+2*total (shore b) (fun x=>C x p) := by
    have h0:=hb p hp false false;have h1:=hb p hp false true
    have h2:=hb p hp true false;have h3:=hb p hp true true
    have t0:=split (shore b) p (fun x=>S x p);have t1:=split (shore b) p (fun x=>L x p)
    have t2:=split (shore b) p (fun x=>C x p);have t3:=split (shore b) p (h g)
    dsimp only [S,L,C,H,atPair,marked] at *
    omega
  have tc:=totalLe pairs _ _ board
  repeat rw [add] at tc
  repeat rw [scale] at tc
  repeat rw [const] at tc
  have n : pairs.length=28 := by decide
  rw [n,swapTotals,swapTotals pairs (shore b),swapTotals pairs (shore b)] at tc
  have per:=totalCong (shore b)
    (fun x=>price (deg g x)+198*deg g x+4*total pairs (L x)+2*total pairs (C x))
    (fun x=>790+2*total pairs (S x)+84*h g x) (fun x _=>allStars (on g x))
  rw [add,add,add,add,add,scale,scale,scale,scale,scale,const,edges] at per
  rw [shLen] at per
  change 2*total (shore b) (fun x=>total pairs (S x))+3*total pairs H+3*(28*total (shore b) (h g))+
    total pairs (fun p=>atPair (bonus p)) ≤ 28*1264+4*total (shore b) (fun x=>total pairs (L x))+
    2*total (shore b) (fun x=>total pairs (C x)) at tc
  change _ + 3*total pairs H + _ ≤1278
  omega

theorem noThree (g : Graph) (b : Bool) (edges : total (shore b) (deg g)=683)
    (bonus : Charge) (hb : paid g b bonus)
    (chart : 108≤total pairs (fun p=>atPair (bonus p))) (roots : fullCount g b=3)
    (geometry : 52≤oddCount g b) : False := by
  have lower:=totalLe (shore b) (fun x=>354*h g x) (fun x=>price (deg g x)) (by
    intro x _
    cases yes : complete g x with
    |true=>simp [h,yes,fullDeg g x yes,price]
    |false=>simp [h,yes])
  rw [scale] at lower
  change 354*fullCount g b≤_ at lower
  have z:=debit g b edges bonus hb
  omega

#print axioms rows
#print axioms debit
#print axioms noThree
end Charge65
