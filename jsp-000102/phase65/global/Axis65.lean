import Matching64
import Triple63
namespace Axis65
open Full62 Lift62 Parity63 Matching64 Triple63
set_option maxHeartbeats 12000000
set_option maxRecDepth 20000
abbrev Degrees (g : Graph) (b : Bool) := ∀x∈shore b,deg g x=5 ∨ deg g x=6 ∨ deg g x=8
def nomFour (g : Graph) (b : Bool) (ds : Degrees g b) (x : Nat) (hx:x∈shore b) :
    deg g x=4 ∨ deg g x=5 ∨ deg g x=6 ∨ deg g x=8 :=Or.inr (ds x hx)
def span (i : Axis) := pairs.filter (fun p=>p.1==i || p.2==i)
def acc (P : List Pair) (f : Field) := total P (fun p=>atPair (f p))
def odd (g : Graph) (b : Bool) : Field :=fun p a c=>marked g b p a c%2
def debit (g : Graph) (b : Bool) : Field :=fun p a d=>
  316+2*faceTotal g b isFull p a d-(2*faceTotal g b c3 p a d+3*marked g b p a d+3*odd g b p a d)
def axisCount (g : Graph) (b : Bool) (i : Axis) :=total (shore b) (fun x=>(on g x i).toNat)
def missing (v : Axis→Bool) (i : Axis) :=(decide (degree v=6) && !(v i)).toNat
def absent (g : Graph) (b : Bool) (i : Axis) :=total (shore b) (fun x=>missing (on g x) i)
private theorem noLow (g : Graph) (b : Bool) (ds : Degrees g b) (p : Pair) (hp:p∈pairs) (a c : Bool) :
    faceTotal g b low p a c=0 :=by
  let l:=cell (shore b) p a c
  have z:=totalCong l (fun x=>low (localDegree (on g x) p)) (fun _=>0) (by
    intro x hx;have dg:=ds x (List.mem_filter.mp hx).1
    have eq:=lost (on g x) p hp
    change localDegree (on g x) p+_+_=deg g x at eq
    have v:=Bool.toNat_le (on g x p.1);have w:=Bool.toNat_le (on g x p.2)
    have lo:¬localDegree (on g x) p≤2:=by omega
    simp [low,lo])
  rw [const] at z;simpa using z
private theorem line (g : Graph) (b : Bool) (six : SixBound g b) (ds : Degrees g b) (p : Pair)
    (hp:p∈pairs) (a c : Bool) :
    debit g b p a c+2*faceTotal g b c3 p a c+3*marked g b p a c+3*odd g b p a c=
      316+2*faceTotal g b isFull p a c:=by
  have z:=sixPrice g b six p hp a c
  change 2*faceTotal g b c3 p a c+3*odd g b p a c+3*marked g b p a c≤
    316+4*faceTotal g b low p a c+2*faceTotal g b isFull p a c at z
  rw [noLow g b ds p hp a c] at z
  unfold debit;omega
private theorem sumLines (g : Graph) (b : Bool) (six : SixBound g b) (ds : Degrees g b)
    (P : List Pair) (hp : ∀p∈P,p∈pairs) :
    acc P (debit g b)+2*acc P (faceTotal g b c3)+3*acc P (marked g b)+3*acc P (odd g b)
    =P.length*1264+2*acc P (faceTotal g b isFull):=by
  have t:=totalCong P
    (fun p=>atPair (debit g b p)+2*atPair (faceTotal g b c3 p)+3*atPair (marked g b p)+3*atPair (odd g b p))
    (fun p=>1264+2*atPair (faceTotal g b isFull p)) (by
      intro p i;have u:=line g b six ds p (hp _ i) false false
      have v:=line g b six ds p (hp _ i) false true;have w:=line g b six ds p (hp _ i) true false
      have z:=line g b six ds p (hp _ i) true true
      dsimp only [atPair];omega)
  repeat rw [add] at t
  repeat rw [scale] at t
  rw [const] at t;exact t
private theorem collection (l : List Nat) (p : Pair) (f : Nat→Nat) :
    atPair (fun a b=>total (cell l p a b) f)=total l f := by
  unfold atPair
  induction l with
  |nil=>rfl
  |cons x t ih=>
    cases a : x.testBit p.1.val <;> cases b : x.testBit p.2.val <;>
      simp [cell,List.filter_cons,a,b,total] at ih ⊢ <;> omega


private theorem aggregateFace (g : Graph) (b : Bool) (P : List Pair) (f : Nat→Nat) :
    acc P (faceTotal g b f)=total (shore b) (fun x=>total P (fun p=>f (localDegree (on g x) p))) :=by
  unfold acc faceTotal
  rw [←swapTotals]
  apply totalCong;intro p _;apply collection
private theorem markSum (g : Graph) (b : Bool) (P : List Pair) :
    acc P (marked g b)=P.length*fullCount g b:=by
  have z:=totalCong P (fun p=>atPair (marked g b p)) (fun _=>fullCount g b) (fun p _=>collection (shore b) p (h g))
  rw [const] at z;exact z

def bitD (v : Axis→Bool) (j : Nat):=(decide (degree v=j)).toNat
private def law (v : Axis→Bool) (i : Axis) : Prop :=
  degree v=5 ∨ degree v=6 ∨ degree v=8 →
    2*total (span i) (fun p=>c3 (localDegree v p))+21*(axes.all v).toNat+48*(v i).toNat
   =2*total (span i) (fun p=>isFull (localDegree v p))+80*bitD v 5+128*bitD v 6+335*bitD v 8+30*missing v i
private instance (v : Axis→Bool) (i : Axis) : Decidable (law v i) :=by unfold law;infer_instance
private def digits (a b c d e f g h : Bool) (i : Axis) := [a,b,c,d,e,f,g,h][i.val]!
private theorem state (v : Axis→Bool) (i : Axis) : law v i := by
  have finite (a b c d e f g h : Bool) (j : Axis) :law (digits a b c d e f g h) j:=by decide +revert +kernel
  have cases' (j : Axis) : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7:=by decide +revert +kernel
  have eq:v=digits (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7):=by
    funext j;rcases cases' j with h|h|h|h|h|h|h|h <;> subst j <;> rfl
  exact eq ▸ finite _ _ _ _ _ _ _ _ i

theorem directional (g : Graph) (b : Bool) (six : SixBound g b) (ds : Degrees g b)
    (h5 : hist g b 5=91) (h6 : hist g b 6=34) (h8 : hist g b 8=3) (i : Axis) :
    48*axisCount g b i=3789+30*absent g b i+3*acc (span i) (odd g b)+acc (span i) (debit g b) := by
  let P:=span i
  have num : P.length=7 :=by
    have nums (t : Axis) : (span t).length=7:=by decide +revert +kernel
    exact nums i
  have t:=sumLines g b six ds P (fun _ hp=>(List.mem_filter.mp hp).1)
  rw [markSum,num] at t
  have q:=totalCong (shore b)
    (fun x=>2*total P (fun p=>c3 (localDegree (on g x) p))+21*h g x+48*(on g x i).toNat)
    (fun x=>2*total P (fun p=>isFull (localDegree (on g x) p))+80*bitD (on g x) 5+
      128*bitD (on g x) 6+335*bitD (on g x) 8+30*missing (on g x) i)
    (fun x hx=>state (on g x) i (ds x hx))
  repeat rw [add] at q
  repeat rw [scale] at q
  rw [←aggregateFace,←aggregateFace] at q
  change 2*acc P (faceTotal g b c3)+21*fullCount g b+48*axisCount g b i =
      2*acc P (faceTotal g b isFull)+80*hist g b 5+128*hist g b 6+335*hist g b 8+30*absent g b i at q
  rw [h5,h6,h8] at q
  change _=3789+30*absent g b i+3*acc P (odd g b)+acc P (debit g b)
  omega

private theorem fullHist (g : Graph) (b : Bool) : fullCount g b=hist g b 8 := by
  apply totalCong;intro x _
  cases hh:complete g x with
  |true=>simp [h,hh,fullDeg g x hh]
  |false=>have ne:deg g x≠8:=by intro e;have w:complete g x=true:=(full_iff_degree_eight g x).mpr e;simp_all
          simp [h,hh,ne]
theorem totalDebit (g : Graph) (b : Bool) (six : SixBound g b) (ds : Degrees g b)
    (h5 : hist g b 5=91) (h6 : hist g b 6=34) (h8 : hist g b 8=3) :
  acc pairs (debit g b)+3*oddCount g b=216 :=by
  have h4:hist g b 4=0:=by
    have z:=totalCong (shore b) (fun x=>(decide (deg g x=4)).toNat) (fun _=>0) (by
      intro x hx;have dd:=ds x hx;have ne:deg g x≠4:=by omega
      simp [ne])
    rw [const] at z;simpa using z
  have t:=sumLines g b six ds pairs (fun _ hp=>hp)
  change tally (debit g b)+2*tally (faceTotal g b c3)+3*tally (marked g b)+3*oddCount g b =
      pairs.length*1264+2*tally (faceTotal g b isFull) at t
  rw [Matching64.markedTotal,fullHist,h8,evaluate g b c3 (.inl rfl) (nomFour g b ds),
      evaluate g b isFull (.inr (.inl rfl)) (nomFour g b ds),h4,h5,h6,h8] at t
  have pp:pairs.length=28:=by decide +kernel
  rw [pp] at t;simp [globalCharge,c3,isFull] at t
  change tally (debit g b)+3*oddCount g b=216;omega

private theorem filterLE (l : List α) (take : α→Bool) (f : α→Nat) : total (l.filter take) f≤total l f :=by
  induction l with
  |nil=>simp [total]
  |cons x l ih=>cases z:take x <;> simp [List.filter_cons,z,total] at ih ⊢ <;>omega
theorem subsetDebit (g : Graph) (b : Bool) (i : Axis) : acc (span i) (debit g b)≤acc pairs (debit g b):=filterLE _ _ _

private theorem rootFilter (l : List Nat) (g : Graph) (p : Pair) (a b : Bool) :
   total (cell l p a b) (h g)=total (l.filter (complete g)) (Triple63.hit p a b) := by
  induction l with
  |nil=>rfl
  |cons x t ih=>
    cases hi : ((x.testBit p.1.val == a) && (x.testBit p.2.val == b)) <;> cases hh : complete g x <;>
      simp [cell,List.filter_cons,hi,hh,total,h,Triple63.hit] at ih ⊢ <;> omega

def scoreRoots (t : List Nat) (P : List Pair) :=
  total P (fun p=>atPair (fun a c=>total t (hit p a c)%2))
theorem computeRoots (g : Graph) (b : Bool) (P : List Pair) :
    acc P (odd g b)=scoreRoots (roots g b) P:=by
  apply totalCong;intro p _
  unfold atPair
  simp only [odd,marked,rootFilter,roots]
#print axioms directional
#print axioms totalDebit
#print axioms computeRoots
end Axis65
