import Boundary69
import Marked69

namespace Interface69
open Full62
open Lift69 (vertex axis restrict)
open Transfer63 (tot)
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

def joining (g : Graph) (h i j : Axis) (s : Bool) : Overlap69.Join :=
  fun b x=>on g (vertex h i j s false b x) j

private theorem crossLayout (h i j : Axis) (ne : h≠i ∧ h≠j ∧ i≠j) (s t : Bool) (x : Quarter69.V) :
    let u:=vertex h i j s t false x
    u<256 ∧
    addr (step u j) h=addr (vertex h i j s (!t) false x) h ∧
    addr u j=addr (vertex h i j s false false x) j ∧
    addr (step u h) j=addr (vertex h i j s false true x) j := by native_decide +revert

private theorem sideLayout (h i j : Axis) (ne : h≠i ∧ h≠j ∧ i≠j) (s t b : Bool) (x : Quarter69.V)
    (a : Quarter69.Axis) :
    let u:=vertex h i j s t b x
    let d:=axis h i j a
    u<256 ∧ d≠j ∧
    addr u d=addr (vertex h i j s t b (Overlap69.lower x a)) d ∧
    addr (step u j) d=addr (vertex h i j s (!t) b (Overlap69.lower x a)) d ∧
    addr u j=addr (vertex h i j s false b x) j ∧
    addr (step u d) j=addr (vertex h i j s false b (Overlap69.flip x a)) j := by native_decide +revert

theorem clean (g : Graph) (sq : free g) (h i j : Axis) (ne : h≠i ∧ h≠j ∧ i≠j) (s t : Bool) :
    Overlap69.Clean (restrict g h i j s t) (restrict g h i j s (!t)) (joining g h i j s) := by
  constructor
  · intro x bad
    have v:=crossLayout h i j ne s t x
    have n:=sq _ v.1 h j ne.2.1
    unfold on at n
    rw [v.2.1,v.2.2.1,v.2.2.2] at n
    exact n ⟨bad.1,bad.2.2.1,bad.2.2.2,bad.2.1⟩
  · intro b x a bad
    have v:=sideLayout h i j ne s t b x a
    have n:=sq _ v.1 _ j v.2.1
    unfold on at n
    rw [v.2.2.1,v.2.2.2.1,v.2.2.2.2.1,v.2.2.2.2.2] at n
    exact n ⟨bad.1,bad.2.2.1,bad.2.2.2,bad.2.1⟩

private theorem sites (h i j : Axis) (ne : h≠i ∧ h≠j ∧ i≠j) (s : Bool) :
    ((List.finRange 32).map (vertex h i j s false false) ++ (List.finRange 32).map (vertex h i j s false true)).Perm
        (QuarterCuts69.half (QuarterCuts69.lows j) i s) := by native_decide +revert

private theorem appendSum (a b : List Nat) : (a++b).sum=a.sum+b.sum := by
  induction a with
  | nil=>simp
  | cons _ _ ih=>simp only [List.cons_append,List.sum_cons,ih];omega

theorem count (g : Graph) (h i j : Axis) (ne : h≠i ∧ h≠j ∧ i≠j) (s : Bool) :
    Overlap69.joinSize (joining g h i j s) = Boundary69.joins g i j s := by
  have p:=Transfer63.permTotal _ _ (sites h i j ne s) (fun x=>(on g x j).toNat)
  simp only [tot,List.map_append,List.map_map,Function.comp_def,appendSum] at p
  change tot (List.finRange 32) (fun x=>(on g (vertex h i j s false false x) j).toNat+
    (on g (vertex h i j s false true x) j).toNat)=_
  rw [Transfer63.totalAdd];exact p

/-- The six-cube enumeration checks this single property on every high marked prism. -/
def highCensus := ∀q : Quarter69.Graph, Quarter69.Free q → Quarter69.horizontal q=109 →
    Quarter69.vertical q=23 → Overlap69.weak q≤1

/-- A marked graph agrees with a listed graph up to relabeling addresses,
    permuting ordinary axes and optionally exchanging the two layers. -/
structure Chart (q r : Quarter69.Graph) where
  point : Quarter69.V → Quarter69.V
  direction : Quarter69.Axis → Quarter69.Axis
  swap : Bool
  allPoints : (Overlap69.vertices.map point).Perm Overlap69.vertices
  allDirs : (Overlap69.dirs.map direction).Perm Overlap69.dirs
  vert : ∀x, q.cross x = r.cross (point x)
  incident : ∀b x i, Overlap69.atX q b x i =
    Overlap69.atX r (if swap then !b else b) (point x) (direction i)

/-- External catalogue coverage. The chart hypotheses concern physical bits. -/
def markedCover := ∀q : Quarter69.Graph, Quarter69.Free q → Quarter69.horizontal q=109 →
    Quarter69.vertical q=23 → ∃ (id : Fin 122) (axis : Fin 6), Nonempty (Chart q (Marked69.high id axis))

private theorem chartSum {q r : Quarter69.Graph} (c : Chart q r)
    (f t : Quarter69.V → Nat) (p : ∀x,f x=t (c.point x)) :
    tot Overlap69.vertices f=tot Overlap69.vertices t:=by
  have v:=Transfer63.permTotal _ _ c.allPoints t
  simp only [tot,List.map_map,Function.comp_def] at v
  rw [funext p];exact v

theorem chartVertical {q r : Quarter69.Graph} (c : Chart q r) :
    Quarter69.vertical q=Quarter69.vertical r :=
  chartSum c _ _ fun x=>congrArg Bool.toNat (c.vert x)

private theorem chartDouble {q r : Quarter69.Graph} (c : Chart q r)
    (x : Quarter69.V) (i : Quarter69.Axis) :
    Overlap69.double q x i = Overlap69.double r (c.point x) (c.direction i):=by
  unfold Overlap69.double
  rw [c.incident false, c.incident true]
  cases c.swap
  · rfl
  · exact Bool.and_comm _ _

private theorem chartStrong {q r : Quarter69.Graph} (c : Chart q r) (x : Quarter69.V) :
    Overlap69.strong q x=Overlap69.strong r (c.point x):=by
  unfold Overlap69.strong
  rw [funext (chartDouble c x)]
  have e:=(List.any_map (l:=Overlap69.dirs) (f:=c.direction)
    (p:=Overlap69.double r (c.point x)))
  simp only [Function.comp_def] at e
  rw [←e]
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true,c.allDirs.mem_iff]

theorem chartWeak {q r : Quarter69.Graph} (c : Chart q r) :
    Overlap69.weak q=Overlap69.weak r :=
  chartSum c _ _ fun x=>congrArg (fun t : Bool=>(!t).toNat) (chartStrong c x)

theorem fromCover (cover : markedCover) : highCensus:=by
  intro q free e v
  obtain ⟨id,j,⟨c⟩⟩:=cover q free e v
  rw [chartWeak c]
  exact Marked69.scanned id j ((chartVertical c).symm.trans v)

theorem localBound (census : highCensus) (g : Graph) (sq : free g) (h i j : Axis)
    (ne : h≠i ∧ h≠j ∧ i≠j) (s t : Bool) (lowH : QuarterCuts69.holes g h i j s t=3)
    (highH : QuarterCuts69.holes g h i j s (!t)=9) (lowE : QuarterCuts69.horizontal g h i j s t=95)
    (highE : QuarterCuts69.horizontal g h i j s (!t)=109) : Boundary69.joins g i j s≤40 := by
  let a:=restrict g h i j s t
  let b:=restrict g h i j s (!t)
  have fa:=Lift69.free g sq h i j ne s t
  have fb:=Lift69.free g sq h i j ne s (!t)
  have ah:Quarter69.holes a=3 := (Lift69.holes g h i j ne s t).trans lowH
  have bh:Quarter69.holes b=9 := (Lift69.holes g h i j ne s (!t)).trans highH
  have ae:Quarter69.horizontal a=95 := (Lift69.horizontal g h i j ne s t).trans lowE
  have be:Quarter69.horizontal b=109 := (Lift69.horizontal g h i j ne s (!t)).trans highE
  have vert:=Quarter69.verticalPartition b
  rw [bh] at vert
  have bv:Quarter69.vertical b=23:=by omega
  rw [←count g h i j ne s]
  exact Overlap69.bound a b _ fa fb (clean g sq h i j ne s t) ah ae bv (census b fb be bv)

#print axioms chartWeak
#print axioms chartVertical
#print axioms fromCover
#print axioms clean
#print axioms count
#print axioms localBound
end Interface69
