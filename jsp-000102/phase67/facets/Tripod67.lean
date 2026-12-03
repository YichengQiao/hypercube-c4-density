import Facet67

namespace Tripod67
open Shore67 Facet67

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

abbrev D := Fin 6
abbrev P := D × D
abbrev Flag := Site × P
def step (x : V) (i : D) : V := ⟨(x.val ^^^ 2^i.val)%64, Nat.mod_lt _ (by decide)⟩
def directions : List P := (List.finRange 6).flatMap fun i =>
  ((List.finRange 6).filter (fun j => j < i)).map (fun j => (i,j))
def mask (p : P) := 2^p.1.val + 2^p.2.val
def selected (m : V) (p : P) : Bool := (m.val &&& mask p) == mask p
def hit (G : Layers) (H : V → Bool) (f : Flag) : Bool :=
  !(H f.1.2) && selected (G f.1.1 f.1.2) f.2

/-- Both ends describe the same physical edge. -/
def Consistent (G : Layers) : Prop := ∀ l x i,
  (G l x).val.testBit i.val = (G l (step x i)).val.testBit i.val
/-- H=true denotes a missing vertical edge. -/
def VerticalClean (G : Layers) (H : V → Bool) : Prop := ∀ x i,
  H x = false → H (step x i) = false →
  ¬ ((G false x).val.testBit i.val = true ∧ (G true x).val.testBit i.val = true)

private def rootFlags (ls : List Site) : List Flag :=
  ls.flatMap fun s => directions.map (fun p => (s,p))
private def weight (m : V) : Nat :=
  let d := wt m.val
  (d==2).toNat + 3*(d==3).toNat + 6*(d==4).toNat + 10*(d==5).toNat + 15*(d==6).toNat
private theorem localWeight (m : V) : (directions.filter (selected m)).length = weight m := by
  native_decide +revert
private theorem consCount (G : Layers) (s : Site) (ls : List Site) (d : Nat) :
    count G (s::ls) d = (wt (G s.1 s.2).val == d).toNat + count G ls d := by
  cases h : (wt (G s.1 s.2).val == d) <;> simp [count,h,Bool.toNat,Nat.add_comm]
private theorem consPrice (G : Layers) (s : Site) (ls : List Site) :
    pairs (count G (s::ls)) = weight (G s.1 s.2) + pairs (count G ls) := by
  simp only [pairs,consCount,weight]
  omega
private theorem sourceCount (G : Layers) (H : V → Bool) (ls : List Site) :
    ((rootFlags ls).filter (hit G H)).length =
    pairs (count G (ls.filter (fun s => H s.2 == false))) := by
  induction ls with
  | nil => rfl
  | cons s ls ih =>
    change (((directions.map (fun p => (s,p))) ++ rootFlags ls).filter _).length = _
    rw [List.filter_append, List.length_append, ih]
    cases h : H s.2 with
    | false =>
      simp only [List.filter_cons, h, beq_self_eq_true, ↓reduceIte,consPrice]
      congr 1
      simpa [List.filter_map,Function.comp_def,hit,h] using localWeight (G s.1 s.2)
    | true =>
      simp [List.filter_map,Function.comp_def,hit,h]

private def corners (p : P) (x : V) (l : Bool) : List Site :=
  [(l,x),(!l,step x p.1),(!l,step x p.2),(l,step (step x p.1) p.2)]
private abbrev related (p : P) (s t : Site) : Prop :=
  (s.1=t.1 ∧ wt (dx s.2 t.2)=2 ∧ dx s.2 t.2=mask p) ∨
  (s.1≠t.1 ∧ (step s.2 p.1=t.2 ∨ step s.2 p.2=t.2))
private theorem geometric (p : P) (x : V) (l : Bool) (legal : p.1≠p.2) :
    (corners p x l).Pairwise (related p) := by
  obtain ⟨i,j⟩ := p
  cases l <;> native_decide +revert
private theorem hasBits (m : V) (p : P) (valid : p.1 ≠ p.2)
    (h : selected m p = true) :
    m.val.testBit p.1.val = true ∧ m.val.testBit p.2.val = true := by
  obtain ⟨i,j⟩ := p
  native_decide +revert
private theorem crossConflict (G : Layers) (H : V → Bool) (cc : Consistent G)
    (vertical : VerticalClean G H) (x y : V) (i : D) (l k : Bool)
    (opp : l≠k) (eq : step x i = y)
    (hx : H x = false) (hy : H y = false)
    (bx : (G l x).val.testBit i.val = true) (byy : (G k y).val.testBit i.val = true) : False := by
  subst y
  have back := (cc k x i).trans byy
  have h := vertical x i hx hy
  cases l <;> cases k <;> simp_all
private theorem conflict (G : Layers) (H : V → Bool) (cc : Consistent G)
    (ok : ∀ l, SquareFree (G l)) (vertical : VerticalClean G H) (p : P)
    (valid : p.1 ≠ p.2) {s t : Site} (hr : related p s t) :
    ¬ (hit G H (s,p) = true ∧ hit G H (t,p) = true) := by
  intro ⟨hs,ht⟩
  simp only [hit,Bool.and_eq_true,Bool.not_eq_true'] at hs ht
  rcases hr with ⟨side,dist,diff⟩ | ⟨opp,first|second⟩
  · have a := beq_iff_eq.mp hs.2
    have b := beq_iff_eq.mp ht.2
    apply ok s.1 s.2 t.2 dist
    exact ⟨by simpa [diff] using a,by simpa [diff,side] using b⟩
  · exact crossConflict G H cc vertical _ _ _ _ _ opp first hs.1 ht.1
      (hasBits _ _ valid hs.2).1 (hasBits _ _ valid ht.2).1
  · exact crossConflict G H cc vertical _ _ _ _ _ opp second hs.1 ht.1
      (hasBits _ _ valid hs.2).2 (hasBits _ _ valid ht.2).2
private theorem atMostOne {α : Type} (a : α → Bool) (ls : List α)
    (h : ls.Pairwise (fun s t => ¬ (a s = true ∧ a t = true))) :
    (ls.filter a).length ≤ 1 := by
  induction ls with
  | nil => simp
  | cons s ls ih =>
    obtain ⟨head,tail⟩ := List.pairwise_cons.mp h
    cases e : a s with
    | false => simpa [e] using ih tail
    | true =>
      have empty : ls.filter a = [] := List.eq_nil_iff_forall_not_mem.mpr (by
        intro t ht
        obtain ⟨mem,yes⟩ := List.mem_filter.mp ht
        exact head t mem ⟨e,yes⟩)
      simp [e,empty]

private abbrev Box := (P × V) × Bool
private def boxes : List Box := directions.flatMap fun p =>
  ((List.finRange 64).filter (fun x => !x.val.testBit p.1.val && !x.val.testBit p.2.val)).flatMap
    (fun x => [((p,x),false),((p,x),true)])
private def members (b : Box) : List Flag :=
  (corners b.1.1 b.1.2 b.2).map (fun s => (s,b.1.1))
private theorem distinctAxes (b : Box) (hb : b ∈ boxes) : b.1.1.1 ≠ b.1.1.2 := by
  native_decide +revert
private def code (f : Flag) :=
  ((f.1.1.toNat*64+f.1.2.val)*6+f.2.1.val)*6+f.2.2.val
private def ord (a b : Flag) : Bool := code a ≤ code b
private theorem rearrange : (rootFlags allSites).Perm (boxes.flatMap members) := by
  have h : (rootFlags allSites).mergeSort ord = (boxes.flatMap members).mergeSort ord := by native_decide
  exact (List.mergeSort_perm _ ord).symm.trans (h ▸ List.mergeSort_perm _ ord)
private theorem boxBound (G : Layers) (H : V → Bool) (cc : Consistent G)
    (ok : ∀ l, SquareFree (G l)) (vertical : VerticalClean G H) (b : Box) (hb : b ∈ boxes) :
    ((members b).filter (hit G H)).length ≤ 1 := by
  let p := b.1.1
  have valid := distinctAxes b hb
  have hp := (geometric p b.1.2 b.2 valid).imp (conflict G H cc ok vertical p valid)
  have cap := atMostOne (fun s => hit G H (s,p)) _ hp
  simpa [members,List.filter_map,Function.comp_def,p] using cap
private theorem sumBound (a : Flag → Bool) (ls : List Box)
    (h : ∀ b ∈ ls, ((members b).filter a).length ≤ 1) :
    ((ls.flatMap members).filter a).length ≤ ls.length := by
  induction ls with
  | nil => simp
  | cons b ls ih =>
    have one := h b (by simp)
    have rest := ih (fun y hy => h y (by simp [hy]))
    simp only [List.flatMap_cons,List.filter_append,List.length_append,List.length_cons]
    omega

/-- Every intact vertical edge together with two incident horizontal directions
    makes a tripod. Each parity shore of each vertical Q3 supports at most one. -/
theorem physicalPairBound (G : Layers) (H : V → Bool) (cc : Consistent G)
    (ok : ∀ l, SquareFree (G l)) (vertical : VerticalClean G H) :
    pairs (histogram G H false) ≤ 480 := by
  change pairs (count G (allSites.filter _)) ≤ 480
  rw [← sourceCount G H allSites]
  rw [(rearrange.filter (hit G H)).length_eq]
  exact Nat.le_trans (sumBound _ _ (boxBound G H cc ok vertical)) (by native_decide)

/-- Application to the facet theorem with the tripod budget derived from physical edges. -/
theorem elevenFromPhysicalTripods (G : Layers) (H : V → Bool) (cc : Consistent G)
    (ok : ∀ l, SquareFree (G l)) (vertical : VerticalClean G H) (h : Nat)
    (absent : mass (histogram G H true) = 2*h)
    (size : mass (histogram G H true) + mass (histogram G H false) = 128)
    (edges : 492 ≤ deg (histogram G H true) + deg (histogram G H false))
    (sixFace : price (histogram G H true) + price (histogram G H false) ≤ 3168) :
    11 ≤ h :=
  eleven G H ok h absent size edges sixFace (physicalPairBound G H cc ok vertical)

#print axioms physicalPairBound
#print axioms elevenFromPhysicalTripods
end Tripod67
