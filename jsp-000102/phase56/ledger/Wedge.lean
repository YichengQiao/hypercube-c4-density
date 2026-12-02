import Std

/-! An arbitrary predicate on sparse edge codes. Only codes of cube edges enter the sums.
    No square-free assumption is needed. The union need only meet every square. -/
namespace Wedge56
set_option maxRecDepth 60000
set_option maxHeartbeats 10000000

abbrev Graph := Nat → Bool
abbrev Face := Nat × Nat × Nat × Nat
def vertices := List.range 256
def axes := List.range 8
def edges : List Nat := axes.flatMap fun i => vertices.filterMap fun x =>
  if x.testBit i then none else some (8*x+i)
def faces : List Face := axes.flatMap fun i => (List.range i).flatMap fun j =>
  vertices.filterMap fun x => if x.testBit i || x.testBit j then none else
    some (8*x+i,8*x+j,8*(x+2^i)+j,8*(x+2^j)+i)
def edgeAt (v i : Nat) := 8 * (if v.testBit i then v-2^i else v) + i
def star (v : Nat) := axes.map (edgeAt v)
def boundary : Face → List Nat
  | (a,b,c,d) => [a,b,c,d]
def corners : Face → List (Nat × Nat)
  | (a,b,c,d) => [(a,b),(a,c),(d,b),(d,c)]
def pairs : List Nat → List (Nat × Nat)
  | [] => []
  | a::t => t.map (fun b => (b,a)) ++ pairs t
def total (l : List α) (f : α → Nat) := (l.map f).sum
def occupancy (U : Graph) (q : Face) := total (boundary q) fun e => (U e).toNat
def full (U : Graph) : Face → Nat
  | (a,b,c,d) => (U a && U b && U c && U d).toNat
def countEdges (U : Graph) := total edges (fun e => (U e).toNat)
def countFull (U : Graph) := total faces (full U)
def wedge (U : Graph) (p : Nat × Nat) := (U p.1 && U p.2).toNat

private def bins (key : α → Nat) : Nat → List α → List α
  | 0, l => l
  | _+1, [] => []
  | _+1, [a] => [a]
  | n+1, a::b::t =>
    let l := a::b::t
    bins key n (l.filter fun x => (key x).testBit n) ++
      bins key n (l.filter fun x => !(key x).testBit n)

private theorem bins_perm (key : α → Nat) (n : Nat) (l : List α) : (bins key n l).Perm l := by
  induction n generalizing l with
  | zero => exact List.Perm.refl _
  | succ n ih =>
    cases l with
    | nil => exact List.Perm.refl _
    | cons a t =>
      cases t with
      | nil => exact List.Perm.refl _
      | cons b t => exact ((ih _).append (ih _)).trans (List.filter_append_perm _ _)
private theorem perm_of_sort {l r : List α} (key : α → Nat) (n : Nat)
    (h : bins key n l = bins key n r) : l.Perm r :=
  (bins_perm key n l).symm.trans (h ▸ bins_perm key n r)

private theorem flattenCon {xs : List α} {f g : α → List β}
    (h : ∀ a ∈ xs, (f a).Perm (g a)) : (xs.flatMap f).Perm (xs.flatMap g) := by
  induction xs with
  | nil => exact .rfl
  | cons a xs ih =>
    exact (h a (by simp)).append (ih fun y hy => h y (by simp [hy]))

private theorem separate (xs : List α) (f g : α → List β) :
    (xs.flatMap fun x => f x ++ g x).Perm (xs.flatMap f ++ xs.flatMap g) := by
  induction xs with
  | nil => exact .rfl
  | cons x xs ih =>
    simp only [List.flatMap_cons,List.append_assoc]
    have h := (ih.append_left (g x)).append_left (f x)
    have s := (List.perm_append_comm (l₁ := g x) (l₂ := xs.flatMap f)).append_right (xs.flatMap g)
    exact h.trans (by simpa only [List.append_assoc] using s.append_left (f x))

private theorem exchange (xs : List α) (ys : List β) (f : α → β → List γ) :
    (xs.flatMap fun x => ys.flatMap (f x)).Perm (ys.flatMap fun y => xs.flatMap fun x => f x y) := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    simp only [List.flatMap_cons]
    exact ((ih.append_left _).trans (separate ys _ _).symm)

private def dirEdges (i : Nat) := vertices.filterMap fun x =>
  if x.testBit i then none else some (8*x+i)
private def dirs := axes.flatMap fun i => (List.range i).map fun j => (i,j)
private def sq (p : Nat × Nat) := vertices.filterMap fun x =>
  if x.testBit p.1 || x.testBit p.2 then none else some
    (8*x+p.1,8*x+p.2,8*(x+2^p.1)+p.2,8*(x+2^p.2)+p.1)
private theorem byDirs : faces = dirs.flatMap sq := by
  simp [faces,dirs,sq,List.flatMap_assoc,List.flatMap_map]
private def twice (l : List α) := l++l
private theorem doubled (l : List α) : (l.flatMap fun v => [v,v]).Perm (twice l) := by
  have h := separate l (fun v => [v]) (fun v => [v])
  simpa [twice] using h

private def vertexLow (i : Nat) (q : Bool) := (vertices.filter fun v => v.testBit i == q).map fun v => edgeAt v i
private def axisCheck (i : Nat) : Bool := vertexLow i true == dirEdges i && vertexLow i false == dirEdges i
private theorem axesOK : axes.all axisCheck = true := by decide +kernel
private theorem oneAxis (i : Nat) (hi : i ∈ axes) :
    (vertices.map fun v => edgeAt v i).Perm ((dirEdges i).flatMap fun e => [e,e]) := by
  have hh := List.all_eq_true.mp axesOK i hi
  obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp hh
  have h1 := beq_iff_eq.mp ha
  have h2 := beq_iff_eq.mp hb
  have hp := (List.filter_append_perm (fun v : Nat => v.testBit i) vertices).map (fun v => edgeAt v i)
  rw [List.map_append] at hp
  have trueEq : vertexLow i true = (vertices.filter fun v => v.testBit i).map (fun v => edgeAt v i) := by simp [vertexLow]
  have falseEq : vertexLow i false = (vertices.filter fun v => !v.testBit i).map (fun v => edgeAt v i) := by simp [vertexLow]
  rw [← trueEq,← falseEq,h1,h2] at hp
  exact hp.symm.trans (doubled _).symm

theorem hands : (vertices.flatMap star).Perm (edges.flatMap fun e => [e,e]) := by
  change (vertices.flatMap fun v => axes.map (edgeAt v)).Perm ((axes.flatMap dirEdges).flatMap _)
  rw [List.flatMap_assoc]
  have ex := exchange vertices axes (fun v i => [edgeAt v i])
  simp only [← List.map_eq_flatMap] at ex
  exact ex.trans (flattenCon fun i hi => oneAxis i hi)

private def edgeSlot (p : Nat × Nat) (e : Nat) : Nat :=
  if e%8 == p.1 then 2+((e/8).testBit p.2).toNat else ((e/8).testBit p.1).toNat
private def cornerSlot (p e : Nat × Nat) : Nat :=
  2 * ((e.2/8).testBit p.1).toNat + ((e.1/8).testBit p.2).toNat
private def atPair (v : Nat) (p : Nat × Nat) := (edgeAt v p.1,edgeAt v p.2)
private def incCheck (p : Nat × Nat) :=
  bins (edgeSlot p) 2 ((sq p).flatMap boundary) ==
    bins (edgeSlot p) 2 (dirEdges p.1 ++ dirEdges p.2)
private def corCheck (p : Nat × Nat) :=
  bins (cornerSlot p) 2 ((sq p).flatMap corners) ==
    bins (cornerSlot p) 2 (vertices.map fun v => atPair v p)

private theorem dirList : dirs = [(1,0),(2,0),(2,1),(3,0),(3,1),(3,2),(4,0),(4,1),(4,2),(4,3),(5,0),(5,1),(5,2),(5,3),(5,4),(6,0),(6,1),(6,2),(6,3),(6,4),(6,5),(7,0),(7,1),(7,2),(7,3),(7,4),(7,5),(7,6)] := by decide +kernel
private theorem inc10 : incCheck (1,0) = true := by decide +kernel
private theorem inc20 : incCheck (2,0) = true := by decide +kernel
private theorem inc21 : incCheck (2,1) = true := by decide +kernel
private theorem inc30 : incCheck (3,0) = true := by decide +kernel
private theorem inc31 : incCheck (3,1) = true := by decide +kernel
private theorem inc32 : incCheck (3,2) = true := by decide +kernel
private theorem inc40 : incCheck (4,0) = true := by decide +kernel
private theorem inc41 : incCheck (4,1) = true := by decide +kernel
private theorem inc42 : incCheck (4,2) = true := by decide +kernel
private theorem inc43 : incCheck (4,3) = true := by decide +kernel
private theorem inc50 : incCheck (5,0) = true := by decide +kernel
private theorem inc51 : incCheck (5,1) = true := by decide +kernel
private theorem inc52 : incCheck (5,2) = true := by decide +kernel
private theorem inc53 : incCheck (5,3) = true := by decide +kernel
private theorem inc54 : incCheck (5,4) = true := by decide +kernel
private theorem inc60 : incCheck (6,0) = true := by decide +kernel
private theorem inc61 : incCheck (6,1) = true := by decide +kernel
private theorem inc62 : incCheck (6,2) = true := by decide +kernel
private theorem inc63 : incCheck (6,3) = true := by decide +kernel
private theorem inc64 : incCheck (6,4) = true := by decide +kernel
private theorem inc65 : incCheck (6,5) = true := by decide +kernel
private theorem inc70 : incCheck (7,0) = true := by decide +kernel
private theorem inc71 : incCheck (7,1) = true := by decide +kernel
private theorem inc72 : incCheck (7,2) = true := by decide +kernel
private theorem inc73 : incCheck (7,3) = true := by decide +kernel
private theorem inc74 : incCheck (7,4) = true := by decide +kernel
private theorem inc75 : incCheck (7,5) = true := by decide +kernel
private theorem inc76 : incCheck (7,6) = true := by decide +kernel
private theorem sqIncOK : dirs.all incCheck = true := by
  rw [dirList]
  simp only [List.all_cons,List.all_nil,Bool.true_and,inc10,inc20,inc21,inc30,inc31,inc32,inc40,inc41,inc42,inc43,inc50,inc51,inc52,inc53,inc54,inc60,inc61,inc62,inc63,inc64,inc65,inc70,inc71,inc72,inc73,inc74,inc75,inc76]

private theorem cor10 : corCheck (1,0) = true := by decide +kernel
private theorem cor20 : corCheck (2,0) = true := by decide +kernel
private theorem cor21 : corCheck (2,1) = true := by decide +kernel
private theorem cor30 : corCheck (3,0) = true := by decide +kernel
private theorem cor31 : corCheck (3,1) = true := by decide +kernel
private theorem cor32 : corCheck (3,2) = true := by decide +kernel
private theorem cor40 : corCheck (4,0) = true := by decide +kernel
private theorem cor41 : corCheck (4,1) = true := by decide +kernel
private theorem cor42 : corCheck (4,2) = true := by decide +kernel
private theorem cor43 : corCheck (4,3) = true := by decide +kernel
private theorem cor50 : corCheck (5,0) = true := by decide +kernel
private theorem cor51 : corCheck (5,1) = true := by decide +kernel
private theorem cor52 : corCheck (5,2) = true := by decide +kernel
private theorem cor53 : corCheck (5,3) = true := by decide +kernel
private theorem cor54 : corCheck (5,4) = true := by decide +kernel
private theorem cor60 : corCheck (6,0) = true := by decide +kernel
private theorem cor61 : corCheck (6,1) = true := by decide +kernel
private theorem cor62 : corCheck (6,2) = true := by decide +kernel
private theorem cor63 : corCheck (6,3) = true := by decide +kernel
private theorem cor64 : corCheck (6,4) = true := by decide +kernel
private theorem cor65 : corCheck (6,5) = true := by decide +kernel
private theorem cor70 : corCheck (7,0) = true := by decide +kernel
private theorem cor71 : corCheck (7,1) = true := by decide +kernel
private theorem cor72 : corCheck (7,2) = true := by decide +kernel
private theorem cor73 : corCheck (7,3) = true := by decide +kernel
private theorem cor74 : corCheck (7,4) = true := by decide +kernel
private theorem cor75 : corCheck (7,5) = true := by decide +kernel
private theorem cor76 : corCheck (7,6) = true := by decide +kernel
private theorem sqCorOK : dirs.all corCheck = true := by
  rw [dirList]
  simp only [List.all_cons,List.all_nil,Bool.true_and,cor10,cor20,cor21,cor30,cor31,cor32,cor40,cor41,cor42,cor43,cor50,cor51,cor52,cor53,cor54,cor60,cor61,cor62,cor63,cor64,cor65,cor70,cor71,cor72,cor73,cor74,cor75,cor76]

private theorem expandReps (l : List α) (n : Nat) : (List.replicate n l).flatten.Perm
    (l.flatMap fun x => List.replicate n x) := by
  induction n with
  | zero => simp
  | succ n ih =>
    change (l ++ _).Perm (l.flatMap fun x => [x] ++ List.replicate n x)
    exact (ih.append_left _).trans (by simpa using (separate l (fun x => [x]) (fun x => List.replicate n x)).symm)
private theorem sevenAxes : (dirs.flatMap fun p => [p.1,p.2]).Perm (axes.flatMap fun i => List.replicate 7 i) :=
  perm_of_sort id 3 (by decide +kernel)

theorem incidences : (faces.flatMap boundary).Perm (edges.flatMap fun e => List.replicate 7 e) := by
  rw [byDirs,List.flatMap_assoc]
  have block : (dirs.flatMap fun p => (sq p).flatMap boundary).Perm
      (dirs.flatMap fun p => dirEdges p.1 ++ dirEdges p.2) :=
    flattenCon fun p hp => perm_of_sort (edgeSlot p) 2 (beq_iff_eq.mp (List.all_eq_true.mp sqIncOK p hp))
  have group := sevenAxes.flatMap_right dirEdges
  simp only [List.flatMap_assoc,List.flatMap_cons,List.flatMap_nil,List.append_nil] at group
  refine (block.trans group).trans ?_
  change List.Perm _ ((axes.flatMap dirEdges).flatMap fun e => List.replicate 7 e)
  rw [List.flatMap_assoc]
  apply flattenCon
  intro a _
  simpa [List.flatMap, List.map_replicate] using expandReps (dirEdges a) 7

private theorem pairsMap (f : Nat → Nat) (l : List Nat) :
    pairs (l.map f) = (pairs l).map fun p => (f p.1,f p.2) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [pairs,ih,List.map_append,List.map_map,Function.comp_def]
private theorem pairOrder : dirs.Perm (pairs axes) :=
  perm_of_sort (fun p => p.1*8+p.2) 6 (by decide +kernel)

theorem allCorners : (faces.flatMap corners).Perm (vertices.flatMap fun v => pairs (star v)) := by
  rw [byDirs,List.flatMap_assoc]
  have block : (dirs.flatMap fun p => (sq p).flatMap corners).Perm
      (dirs.flatMap fun p => vertices.map fun v => atPair v p) :=
    flattenCon fun p hp => perm_of_sort (cornerSlot p) 2 (beq_iff_eq.mp (List.all_eq_true.mp sqCorOK p hp))
  have h := exchange dirs vertices (fun p v => [atPair v p])
  simp only [← List.map_eq_flatMap] at h
  refine (block.trans h).trans (flattenCon ?_)
  intro v _
  rw [star,pairsMap]
  exact pairOrder.map (fun p => atPair v p)
theorem face_length : faces.length = 1792 := by decide

theorem sumPerm {l r : List α} (f : α → Nat) (hp : l.Perm r) : total l f = total r f := by
  induction hp with
  | nil => rfl
  | cons a h ih => exact congrArg (fun n => f a + n) ih
  | swap a b l => change f b + (f a + total l f) = f a + (f b + total l f); omega
  | trans _ _ ih ij => exact ih.trans ij

theorem sumAppend (xs ys : List α) (f : α → Nat) :
    total (xs++ys) f = total xs f + total ys f := by
  induction xs with
  | nil => simp [total]
  | cons a xs ih =>
    change f a + total (xs++ys) f = (f a + total xs f) + total ys f
    rw [ih];omega
theorem sumFlat (xs : List α) (g : α → List β) (f : β → Nat) :
    total (xs.flatMap g) f = total xs (fun a => total (g a) f) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [List.flatMap_cons,sumAppend,ih]
    rfl
theorem sumBound (xs : List α) (f g : α → Nat) (k c : Nat)
    (h : ∀ a ∈ xs, k * f a ≤ g a + c) : k * total xs f ≤ total xs g + c * xs.length := by
  induction xs with
  | nil => simp [total]
  | cons a xs ih =>
    have h1 := h a (by simp)
    have h2 := ih (fun y hy => h y (by simp [hy]))
    change k * (f a + total xs f) ≤ (g a + total xs g) + c * (xs.length+1)
    rw [Nat.mul_add,Nat.mul_add];omega

theorem repeated (xs : List α) (f : α → Nat) (k : Nat) :
    total (xs.flatMap fun e => List.replicate k e) f = k * total xs f := by
  have single (a : α) : total (List.replicate k a) f = k * f a := by
    induction k with
    | zero => simp [total]
    | succ k ih =>
      change f a + total (List.replicate k a) f = (k+1)*f a
      rw [ih,Nat.add_mul];omega
  induction xs with
  | nil => simp [total]
  | cons a xs ih =>
    rw [List.flatMap_cons,sumAppend,ih,single]
    change _ = k*(f a + total xs f)
    rw [Nat.mul_add]

def tri : Nat → Nat | 0 => 0 | k+1 => k + tri k
theorem degreePrice (i : Fin 9) : 5*i.val ≤ tri i.val + 15 := by
  revert i;decide

theorem vertexPairs (U : Graph) (xs : List Nat) :
    total (pairs xs) (wedge U) = tri (total xs (fun e => (U e).toNat)) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [pairs,sumAppend,ih]
    have h (s : List Nat) : total (s.map (fun b => (b,a))) (wedge U) =
        if U a then total s (fun e => (U e).toNat) else 0 := by
      induction s with
      | nil => cases U a <;> rfl
      | cons e s ih' =>
        change (U e && U a).toNat + total (s.map (fun b => (b,a))) (wedge U) = _
        rw [ih']
        cases h1 : U a <;> cases h2 : U e <;> simp [total,h1,h2]
    rw [h]
    change _ = tri ((U a).toNat + total xs (fun e => (U e).toNat))
    cases U a <;> simp [tri,Nat.one_add]

theorem sizeBound (U : Graph) (xs : List Nat) :
    total xs (fun e => (U e).toNat) ≤ xs.length := by
  induction xs with
  | nil => exact Nat.le_refl 0
  | cons a t ih =>
    change (U a).toNat + total t _ ≤ t.length+1
    cases U a <;> simp <;> omega

private theorem localFace (U : Graph) (q : Face) (hn : 0 < occupancy U q) :
    total (corners q) (wedge U) + 1 ≤ occupancy U q + full U q := by
  rcases q with ⟨a,b,c,d⟩
  cases ha : U a <;> cases hb : U b <;> cases hc : U c <;> cases hd : U d <;>
    simp [occupancy,boundary,full,corners,total,wedge,ha,hb,hc,hd] at *

private theorem faceBound (U : Graph) (qs : List Face) (hn : ∀ q ∈ qs, 0 < occupancy U q) :
    total qs (fun q => total (corners q) (wedge U)) + qs.length ≤
      total qs (occupancy U) + total qs (full U) := by
  induction qs with
  | nil => exact Nat.le_refl 0
  | cons q qs ih =>
    have a := localFace U q (hn q (by simp))
    have b := ih (fun t ht => hn t (by simp [ht]))
    change (total (corners q) (wedge U) + total qs _) + (qs.length+1) ≤
      (occupancy U q + total qs _) + (full U q + total qs _)
    omega

/-- For any actual Q8 edge predicate meeting every coordinate square, the number of
    selected edges is bounded by the number of completely selected coordinate squares. -/
theorem bound (U : Graph) (hn : ∀ q ∈ faces, 0 < occupancy U q) :
    3 * countEdges U ≤ 2048 + countFull U := by
  let bit := fun e => (U e).toNat
  let degree := fun v => total (star v) bit
  let vw := fun v => total (pairs (star v)) (wedge U)
  have localV (v : Nat) : 5 * degree v ≤ vw v + 15 := by
    have hd := sizeBound U (star v)
    have hs : (star v).length = 8 := by simp [star,axes]
    rw [hs] at hd
    change 5 * total (star v) bit ≤ total (pairs (star v)) (wedge U) + 15
    rw [vertexPairs]
    exact degreePrice ⟨total (star v) bit, by dsimp [bit];omega⟩
  have vb := sumBound vertices degree vw 5 15 (fun x _ => localV x)
  have fb := faceBound U faces hn
  have hh := sumPerm bit hands
  have hi := sumPerm bit incidences
  have hw := sumPerm (wedge U) allCorners
  change total (vertices.flatMap star) bit = total (edges.flatMap fun e => List.replicate 2 e) bit at hh
  rw [sumFlat,repeated] at hh hi
  rw [sumFlat,sumFlat] at hw
  change total vertices degree = 2 * countEdges U at hh
  change total faces (occupancy U) = 7 * countEdges U at hi
  change total faces (fun q => total (corners q) (wedge U)) = total vertices vw at hw
  change _ + faces.length ≤ _ + countFull U at fb
  have vv : vertices.length = 256 := by decide
  rw [vv,hh] at vb
  rw [face_length,hw,hi] at fb
  omega

#print axioms bound

end Wedge56
