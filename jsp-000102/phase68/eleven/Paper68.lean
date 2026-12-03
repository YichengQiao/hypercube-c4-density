import Witness297
import Witness300
import Eleven67
namespace Paper68
open Facet67 Shore67

/-- Two Q6 sheets and the vertical edges at the complement of H. -/
def legal (G : Layers) (H : V→Bool) : Prop :=
  Tripod67.Consistent G ∧ (∀l,SquareFree (G l)) ∧ Tripod67.VerticalClean G H

/-- Pure seven-cube extremal input. Coverage by small-face capacities is checked by
    the two enumerators; the 355 terminal formulas have separate proof files. -/
def ceiling53 : Prop := ∀G H,legal G H → Measure67.holes H=11 → Layer67.horizontal G≤244

/-- Exact extremum in the physical Q7 facet, attained by the included endpoint list. -/
theorem exact53 (cert : ceiling53) :
    (∀G H,legal G H → Measure67.holes H=11 → 53+Layer67.horizontal G≤297) ∧
    ∃G H,legal G H ∧ Measure67.holes H=11 ∧ 53+Layer67.horizontal G=297 := by
  constructor
  · intro G H g h;have z:=cert G H g h;omega
  · have z:=Witness297.actual
    obtain ⟨_,_,_,_,consistent,square,vertical,holes,hor⟩:=z
    exact ⟨_,_,⟨consistent,square,vertical⟩,holes,by rw [hor]⟩

private def fill (H : V→Bool) (x : V) (y : V) := H y || (y==x)
private theorem addOne (xs : List V) (H : V→Bool) (x : V) (absent : H x=false)
    (nd : xs.Nodup) :
    (xs.filter (fill H x)).length = (xs.filter H).length + (if x∈xs then 1 else 0) := by
  induction xs with
  | nil=>simp
  | cons y ys ih=>
    obtain ⟨away,fresh⟩:=List.nodup_cons.mp nd
    have rec:=ih fresh
    by_cases eq:y=x
    · subst y;simp [List.filter_cons,fill,absent,away] at rec ⊢;exact rec
    · have neq : x≠y:=Ne.symm eq
      cases h:H y <;> by_cases hm:x∈ys <;>
        simp [List.filter_cons,fill,eq,neq,h,hm] at rec ⊢ <;> omega

private theorem enlarge (H : V→Bool) (k : Nat) (tot : Measure67.holes H+k=11) :
    ∃H' : V→Bool,Measure67.holes H'=11 ∧ ∀x,H x=true → H' x=true := by
  induction k generalizing H with
  | zero=>exact ⟨H,by omega,fun _ h=>h⟩
  | succ k ih=>
    have missing : ∃x,H x=false := by
      apply Classical.byContradiction
      intro neg
      have same : H=fun _=>true := by
        funext x;cases e:H x with
        | false=>exact False.elim (neg ⟨x,e⟩)
        | true=>rfl
      rw [same] at tot
      have n : Measure67.holes (fun _=>true)=64:=by decide
      omega
    obtain ⟨x,hx⟩:=missing
    have mem : ∀x : V,x∈List.finRange 64 :=by decide +kernel
    have inside:=mem x
    have nd : (List.finRange 64).Nodup:=by decide +kernel
    have eq:=addOne (List.finRange 64) H x hx nd
    simp only [if_pos inside] at eq
    change Measure67.holes (fill H x)=Measure67.holes H+1 at eq
    obtain ⟨K,sz,sub⟩:=ih (fill H x) (by omega)
    exact ⟨K,sz,fun y he=>sub y (by simp [fill,he])⟩

/-- Deleting only vertical edges carries the 53-edge bound to all larger vertical counts. -/
theorem threshold (cert : ceiling53) (G : Layers) (H : V→Bool) (ok : legal G H)
    (dense : 245≤Layer67.horizontal G) : 12≤Measure67.holes H := by
  by_cases small : Measure67.holes H≤11
  · obtain ⟨K,n,sub⟩:=enlarge H (11-Measure67.holes H) (by omega)
    have rev (x : V) (no : K x=false) : H x=false :=by
      cases e:H x with
      |false=>rfl
      |true=>have z:=sub x e;simp_all
    have vert : Tripod67.VerticalClean G K:=fun x i a b=>ok.2.2 x i (rev _ a) (rev _ b)
    have z:=cert G K ⟨ok.1,ok.2.1,vert⟩ n
    omega
  · omega

def sixCeiling : Prop := ∀ M : V→V,Columns67.Consistent M → SquareFree M → Columns67.edgeCount M≤132

/-- Physical A profile, all 56 choices and either side. The only numerical inputs
    are the ordinary six-cube maximum and the separate seven-cube result. -/
theorem twelve (q6 : sixCeiling) (q7 : ceiling53) (g : Full62.Graph) (sq : Full62.free g)
    (h i : Full62.Axis) (ne : i≠h) (heavy : Physical66.direction g h=88)
    (lights : ∀k : Full62.Axis,k≠h → Physical66.direction g k=85) (s : Bool) :
    12≤Relabel67.holeCount g h i s ∧ Relabel67.holeCount g h i s≤28 := by
  let q:=Relabel67.normalize g h i
  have fs:=Relabel67.squares g h i sq
  have q6b (a b : Bool) :=q6 _ (Address67.consistent q fs a b) (Address67.horizontalClean q fs a b)
  have t:=Columns67.four510 (Address67.layers q) (fun k=>(Address67.direction_eq q k).trans (Relabel67.lights g h i ne lights k))
  have low (a : Bool) : 12≤Relabel67.holeCount g h i a :=by
    have E : 245≤Layer67.horizontal (Address67.layers q a) := by
      have u:=q6b false false;have v:=q6b false true;have w:=q6b true false;have z:=q6b true true
      cases a <;> unfold Layer67.horizontal <;> omega
    have H:=threshold q7 _ _ ⟨Address67.consistent q fs a,Address67.horizontalClean q fs a,Address67.verticalClean q fs a⟩ E
    exact Nat.le_trans H (Nat.le_of_eq (Relabel67.holes g h i ne a))
  have a:=low false;have b:=low true;have t40:=Eleven67.forty g h i ne heavy
  cases s <;> omega
def ceiling52 : Prop := ∀G H,legal G H → Measure67.holes H=12 → Layer67.horizontal G≤248

theorem exact52 (cert : ceiling52) :
    (∀G H,legal G H → Measure67.holes H=12 → 52+Layer67.horizontal G≤300) ∧
    ∃G H,legal G H ∧ Measure67.holes H=12 ∧ 52+Layer67.horizontal G=300 := by
  constructor
  · intro G H g h;have z:=cert G H g h;omega
  · obtain ⟨_,_,_,_,c,s,v,h,e⟩:=Witness300.actual
    exact ⟨_,_,⟨c,s,v⟩,h,by rw [e]⟩

/-- Boundary loads of the six common directions in the two original Q7 facets. -/
theorem boundary (q6 : sixCeiling) (q7 : ceiling52) (g : Full62.Graph) (sq : Full62.free g)
    (h i : Full62.Axis) (ne : i≠h) (lights : ∀k : Full62.Axis,k≠h → Physical66.direction g k=85)
    (s : Bool) (twelveH : Relabel67.holeCount g h i s=12) :
    let G:=Address67.layers (Relabel67.normalize g h i)
    let a:=Layer67.horizontal (G s)
    let b:=Layer67.horizontal (G (!s))
    (a=246 ∧ b=264) ∨ (a=247 ∧ b=263) ∨ (a=248 ∧ b=262) := by
  let q:=Relabel67.normalize g h i
  have fs:=Relabel67.squares g h i sq
  have sums:=Columns67.four510 (Address67.layers q) (fun k=>(Address67.direction_eq q k).trans (Relabel67.lights g h i ne lights k))
  have bar:=q7 (Address67.layers q s) _ ⟨Address67.consistent q fs s,Address67.horizontalClean q fs s,Address67.verticalClean q fs s⟩
    ((Relabel67.holes g h i ne s).trans twelveH)
  have x:=q6 _ (Address67.consistent q fs (!s) false) (Address67.horizontalClean q fs (!s) false)
  have y:=q6 _ (Address67.consistent q fs (!s) true) (Address67.horizontalClean q fs (!s) true)
  change (Layer67.horizontal (Address67.layers q s)=246 ∧ Layer67.horizontal (Address67.layers q (!s))=264) ∨
    (Layer67.horizontal (Address67.layers q s)=247 ∧ Layer67.horizontal (Address67.layers q (!s))=263) ∨
    (Layer67.horizontal (Address67.layers q s)=248 ∧ Layer67.horizontal (Address67.layers q (!s))=262)
  cases s <;> simp only [Bool.not_false,Bool.not_true] at * <;> unfold Layer67.horizontal at * <;> omega
#print axioms exact52
#print axioms boundary
#print axioms exact53
#print axioms threshold
#print axioms twelve
end Paper68
