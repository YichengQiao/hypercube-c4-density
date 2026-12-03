import Paper70

namespace Light71
open Full62 QuarterCuts69 Boundary69
open Transfer63 (tot totalAdd permTotal)
open Physical66 (direction)
set_option maxRecDepth 10000

/-- Physical edges counted once each at the lower endpoint. -/
def edgeCount (g : Graph) := tot axes (direction g)
def away (h i : Axis) := axes.filter (fun d => d != h && d != i)
/-- All edges of the i-side in directions different from h and i. -/
def interior (g : Graph) (h i : Axis) (s : Bool) :=
  tot (away h i) (fun d => joins g i d s)

private theorem split (v : List Nat) (i : Axis) (s : Bool) (f : Nat→Nat) :
    tot (half v i s) f + tot (half v i (!s)) f = tot v f := by
  induction v with
  | nil => rfl
  | cons x xs ih =>
    cases s <;> cases q : x.testBit i.val <;>
      simp [tot, half, List.filter_cons, q] at * <;> omega

private theorem pull (v : List Axis) (hd : v.Nodup) (d : Axis) (hm : d ∈ v) (f : Axis→Nat) :
    tot v f = f d + tot (v.filter (fun k => k != d)) f := by
  have eq := permTotal v _ (List.perm_cons_erase hm) f
  rw [hd.erase_eq_filter d] at eq
  exact eq

private theorem nd : axes.Nodup := by decide +kernel
private theorem member (d : Axis) : d ∈ axes := by decide +revert +kernel
private theorem out (f : Axis→Nat) (h i : Axis) (ne : h ≠ i) :
    tot axes f = f h + f i + tot (away h i) f := by
  let v := axes.filter (fun k => k != h)
  have hi : i ∈ v := by simp [v,member,Ne.symm ne]
  have hv : v.Nodup := nd.filter _
  have p := pull v hv i hi f
  have q := pull axes nd h (member h) f
  have r : v.filter (fun k => k != i) = away h i := by
    simp only [v,away,List.filter_filter,Bool.and_comm]
  rw [r] at p
  change tot axes f = f h + tot v f at q
  omega

theorem partition (g : Graph) (h i : Axis) (hi : h ≠ i) (s : Bool) :
    edgeCount g = direction g h + direction g i + interior g h i s + interior g h i (!s) := by
  have rest : interior g h i s + interior g h i (!s) = tot (away h i) (direction g) := by
    unfold interior
    rw [← totalAdd]
    apply congrArg List.sum
    apply List.map_congr_left
    intro d _
    exact split (lows d) i s (fun x => (on g x d).toNat)
  have q := out (direction g) h i hi
  unfold edgeCount
  omega

theorem interior_eq_shore (g : Graph) (h i j : Axis) (s t : Bool)
    (ne : h ≠ i ∧ h ≠ j ∧ i ≠ j) : interior g h i s = shore g h i j s t := by
  have hj : j ∈ away h i := by simp [away,member,Ne.symm ne.2.1,Ne.symm ne.2.2]
  have hv : (away h i).Nodup := nd.filter _
  have p := pull _ hv j hj (fun d => joins g i d s)
  have r : (away h i).filter (fun k => k != j) = others h i j := by
    simp only [away,others,List.filter_filter,Bool.and_comm]
  rw [r] at p
  have v : horizontal g h i j s t + horizontal g h i j s (!t) =
      tot (others h i j) (fun d => joins g i d s) := by
    unfold horizontal
    rw [← totalAdd]
    apply congrArg List.sum
    apply List.map_congr_left
    intro d _
    exact split (half (lows d) i s) j t (fun x => (on g x d).toNat)
  unfold Boundary69.shore interior
  rw [v,p,Nat.add_comm]

/-- The two numerical inputs refer to the actual induced halves, without a profile assumption. -/
theorem smallPair (g : Graph) (h i : Axis) (hi : h ≠ i) (s : Bool)
    (he : 683 ≤ edgeCount g) (hs : direction g h + direction g i ≤ 170)
    (wide : 51 ≤ joins g i h s → interior g h i s ≤ 248)
    (other : interior g h i (!s) ≤ 264) : joins g i h s ≤ 50 := by
  have sum := partition g h i hi s
  by_cases p : 51 ≤ joins g i h s
  · have := wide p
    omega
  · omega

private theorem third (h i : Axis) : ∃ j : Axis, h ≠ j ∧ i ≠ j := by
  by_cases h0 : h ≠ 0 ∧ i ≠ 0
  · exact ⟨0,h0⟩
  by_cases h1 : h ≠ 1 ∧ i ≠ 1
  · exact ⟨1,h1⟩
  have t : ∀ (x y : Fin 8), ¬ (x ≠ 0 ∧ y ≠ 0) → ¬ (x ≠ 1 ∧ y ≠ 1) →
      x ≠ 2 ∧ y ≠ 2 := by decide +kernel
  exact ⟨2,t h i h0 h1⟩

def WideUpper : Prop :=
  ∀ (g : Graph), free g → ∀ h i, h ≠ i → ∀ s, 51 ≤ joins g i h s → interior g h i s ≤ 248

theorem smallPairFree (facts : Quarter69.UpperInputs) (wide : WideUpper)
    (g : Graph) (sq : free g) (h i : Axis) (hi : h ≠ i) (s : Bool)
    (he : 683 ≤ edgeCount g) (hs : direction g h + direction g i ≤ 170) :
    joins g i h s ≤ 50 := by
  obtain ⟨j,hj,ij⟩ := third h i
  apply smallPair g h i hi s he hs (wide g sq h i hi s)
  rw [interior_eq_shore g h i j (!s) false ⟨hi,hj,ij⟩]
  exact ShoreLower69.ceiling facts g sq h i j (!s) false ⟨hi,hj,ij⟩
private theorem complementCount (l : List Nat) (f : Nat → Bool) :
    (l.filter (fun x => !(f x))).length + tot l (fun x => (f x).toNat) = l.length := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    cases q : f x <;> simp [tot, List.filter_cons, q] at * <;> omega

theorem sideTotal (g : Graph) (h i : Axis) (hi : h ≠ i) (s : Bool) :
    Relabel67.holeCount g h i s + joins g i h s = 64 := by
  have eq : half (lows h) i s = Relabel67.addresses h i s := by
    simp only [half,lows,Relabel67.addresses,List.filter_filter,Bool.and_comm]
  have c := (Relabel67.addressesPerm h i (Ne.symm hi) s).length_eq
  simp only [List.length_map,List.length_finRange] at c
  unfold Relabel67.holeCount Boundary69.joins
  rw [eq]
  exact (complementCount _ (fun x => on g x h)).trans c.symm

theorem sumHoles (g : Graph) (h i : Axis) (hi : h ≠ i) (s : Bool) :
    Relabel67.holeCount g h i s + Relabel67.holeCount g h i (!s) + direction g h = 128 := by
  have e := sideTotal g h i hi s
  have f := sideTotal g h i hi (!s)
  have k : joins g i h s + joins g i h (!s) = direction g h :=
    split (lows h) i s _
  omega

#print axioms sideTotal
#print axioms sumHoles
#print axioms partition
#print axioms smallPair
#print axioms smallPairFree
end Light71
