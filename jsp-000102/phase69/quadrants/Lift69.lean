import QuarterCuts69
import Quarter69

namespace Lift69
open Full62
open QuarterCuts69 (loc others)
open Transfer63 (tot)
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

abbrev V := Quarter69.V
abbrev D := Quarter69.Axis
def axis (h i j : Axis) (d : D) : Axis := ((others h i j)[d.val]?).getD 0

/-- Insert three zero bits, in ascending positions, before setting the fixed
    light bits and the layer bit. All five remaining coordinates keep order. -/
def insertZero (x a : Nat) := x % 2^a + 2^(a+1)*(x / 2^a)
def vertex (h i j : Axis) (s t b : Bool) (x : V) : Nat :=
  let low := min h.val (min i.val j.val)
  let high := max h.val (max i.val j.val)
  let mid := h.val+i.val+j.val-low-high
  insertZero (insertZero (insertZero x.val low) mid) high +
    2^i.val*s.toNat + 2^j.val*t.toNat + 2^h.val*b.toNat

def restrict (g : Graph) (h i j : Axis) (s t : Bool) : Quarter69.Graph where
  on b d x := on g (vertex h i j s t b x) (axis h i j d)
  cross x := on g (vertex h i j s t false x) h

private theorem axesMap (h i j : Axis) (ne : h≠i ∧ h≠j ∧ i≠j) :
    (List.finRange 5).map (axis h i j)=others h i j := by native_decide +revert
private theorem axisNe (h i j : Axis) (ne : h≠i ∧ h≠j ∧ i≠j) (a b : D) (ab : a.val<b.val) :
    axis h i j a≠axis h i j b := by native_decide +revert
private theorem axisNeHeavy (h i j : Axis) (ne : h≠i ∧ h≠j ∧ i≠j) (a : D) :
    axis h i j a≠h := by native_decide +revert
private theorem valid (h i j : Axis) (ne : h≠i ∧ h≠j ∧ i≠j) (s t b : Bool) (x : V) :
    vertex h i j s t b x<256 := by native_decide +revert
private theorem lightStep (h i j : Axis) (ne : h≠i ∧ h≠j ∧ i≠j) (s t b : Bool) (x : V)
    (a : D) (low : x.val.testBit a.val=false) :
    vertex h i j s t b (Quarter69.up x a)=step (vertex h i j s t b x) (axis h i j a) := by
  native_decide +revert
private theorem heavyStep (h i j : Axis) (ne : h≠i ∧ h≠j ∧ i≠j) (s t : Bool) (x : V) :
    vertex h i j s t true x=step (vertex h i j s t false x) h := by native_decide +revert

/-- Every horizontal or vertical four-cycle of this physical six-cube would
    be a coordinate square of the ambient graph. -/
theorem free (g : Graph) (sq : Full62.free g) (h i j : Axis) (ne : h≠i ∧ h≠j ∧ i≠j) (s t : Bool) :
    Quarter69.Free (restrict g h i j s t) := by
  constructor
  · intro b a c x ac xa xc bad
    have forbidden:=sq _ (valid h i j ne s t b x) _ _ (axisNe h i j ne a c ac)
    simp only [restrict,lightStep h i j ne s t b x a xa,lightStep h i j ne s t b x c xc] at bad
    exact forbidden ⟨bad.1,bad.2.1,bad.2.2.2,bad.2.2.1⟩
  · intro a x xa bad
    have forbidden:=sq _ (valid h i j ne s t false x) _ _ (axisNeHeavy h i j ne a)
    simp only [restrict,lightStep h i j ne s t false x a xa,heavyStep h i j ne s t x] at bad
    exact forbidden ⟨bad.1,bad.2.2.1,bad.2.2.2,bad.2.1⟩

private theorem heavyList (h i j : Axis) (ne : h≠i ∧ h≠j ∧ i≠j) (s t : Bool) :
    (List.finRange 32).map (vertex h i j s t false)=loc h i j s t := by native_decide +revert
private theorem lightList (h i j : Axis) (ne : h≠i ∧ h≠j ∧ i≠j) (s t : Bool) (d : D) :
    ((Quarter69.starts d).map (vertex h i j s t false) ++
     (Quarter69.starts d).map (vertex h i j s t true)).Perm
      (loc (axis h i j d) i j s t) := by native_decide +revert

private theorem bits (xs : List α) (p : α→Bool) :
    (xs.filter p).length=tot xs (fun x=>(p x).toNat) := by
  induction xs with
  | nil=>rfl
  | cons x xs ih=>cases q:p x <;> simp [tot,q,Bool.toNat] at * <;> omega
theorem holes (g : Graph) (h i j : Axis) (ne : h≠i ∧ h≠j ∧ i≠j) (s t : Bool) :
    Quarter69.holes (restrict g h i j s t)=QuarterCuts69.holes g h i j s t := by
  unfold QuarterCuts69.holes
  rw [bits,←heavyList h i j ne s t]
  simp only [tot,Quarter69.holes,Quarter69.sumOn,restrict,QuarterCuts69.missing,List.map_map,Function.comp_def]

private theorem appendSum (a b : List Nat) : (a++b).sum=a.sum+b.sum := by
  induction a with
  | nil=>simp
  | cons _ _ ih=>simp only [List.cons_append,List.sum_cons,ih];omega
theorem column (g : Graph) (h i j : Axis) (ne : h≠i ∧ h≠j ∧ i≠j) (s t : Bool) (d : D) :
    Quarter69.column (restrict g h i j s t) d=QuarterCuts69.column g (axis h i j d) i j s t := by
  have p:=Transfer63.permTotal _ _ (lightList h i j ne s t d) (fun x=>(on g x (axis h i j d)).toNat)
  simpa only [Quarter69.column,Quarter69.half,Quarter69.sumOn,restrict,QuarterCuts69.column,tot,
    List.map_append,List.map_map,Function.comp_def,appendSum] using p

theorem horizontal (g : Graph) (h i j : Axis) (ne : h≠i ∧ h≠j ∧ i≠j) (s t : Bool) :
    Quarter69.horizontal (restrict g h i j s t)=QuarterCuts69.horizontal g h i j s t := by
  let a:=restrict g h i j s t
  change tot (List.finRange 5) (Quarter69.half a false) + tot (List.finRange 5) (Quarter69.half a true)=_
  rw [←Transfer63.totalAdd]
  change tot (List.finRange 5) (Quarter69.column a)=_
  unfold QuarterCuts69.horizontal
  rw [←axesMap h i j ne]
  simp only [tot,List.map_map,Function.comp_def]
  exact congrArg List.sum (List.map_congr_left (fun d _=>column g h i j ne s t d))

private theorem sameCap (k : Fin 33) : Quarter69.capacity k.val=QuarterCuts69.cap k.val := by
  decide +revert +kernel
theorem bound (facts : Quarter69.UpperInputs) (g : Graph) (sq : Full62.free g)
    (h i j : Axis) (ne : h≠i ∧ h≠j ∧ i≠j) (s t : Bool) :
    QuarterCuts69.horizontal g h i j s t≤QuarterCuts69.cap (QuarterCuts69.holes g h i j s t) := by
  let a:=restrict g h i j s t
  have b:=Quarter69.upper facts a (free g sq h i j ne s t)
  have v:=Quarter69.verticalPartition a
  have k : Quarter69.holes a<33:=by omega
  have c:=sameCap ⟨Quarter69.holes a,k⟩
  change Quarter69.capacity (Quarter69.holes a)=QuarterCuts69.cap (Quarter69.holes a) at c
  rw [c] at b
  simpa only [a,horizontal g h i j ne s t,holes g h i j ne s t] using b

theorem twoTwelves (facts : Quarter69.UpperInputs) (g : Graph) (sq : Full62.free g)
    (h i j : Axis) (s t : Bool) (ne : h≠i ∧ h≠j ∧ i≠j)
    (light : ∀d∈others h i j,Physical66.direction g d=85)
    (first : QuarterCuts69.marginal g h i s=12) (second : QuarterCuts69.marginal g h j t=12) :
    QuarterCuts69.holes g h i j s t=3 ∨ QuarterCuts69.holes g h i j s t=4 ∨
    QuarterCuts69.holes g h i j s t=5 :=
  QuarterCuts69.twoTwelves g h i j s t ne light (bound facts g sq h i j ne) first second

theorem uniqueTwelve (facts : Quarter69.UpperInputs) (g : Graph) (sq : Full62.free g)
    (h i j : Axis) (s t : Bool) (ne : h≠i ∧ h≠j ∧ i≠j)
    (light : ∀d∈others h i j,Physical66.direction g d=85)
    (first : QuarterCuts69.marginal g h i s=12) (balanced : QuarterCuts69.holes g h i j s t=6) :
    QuarterCuts69.marginal g h j t≠12 :=
  QuarterCuts69.uniqueTwelve g h i j s t ne light (bound facts g sq h i j ne) first balanced

#print axioms free
#print axioms holes
#print axioms horizontal
#print axioms bound
#print axioms twoTwelves
#print axioms uniqueTwelve
end Lift69
