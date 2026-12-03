import Shore67
namespace Facet67

abbrev Histo := Nat → Nat
def mass (n : Histo) := n 0 + n 1 + n 2 + n 3 + n 4 + n 5 + n 6
def deg (n : Histo) := n 1 + 2*n 2 + 3*n 3 + 4*n 4 + 5*n 5 + 6*n 6
/-- Four times the 3-star count, plus the six-face corrections, shifted by five per vertex. -/
def price (n : Histo) := 9*n 3 + 21*n 4 + 45*n 5 + 87*n 6
def pairs (n : Histo) := n 2 + 3*n 3 + 6*n 4 + 10*n 5 + 15*n 6
def slack (z o : Histo) :=
  330*z 0 + 246*z 1 + 162*z 2 + 96*z 3 + 36*z 4 +
  174*o 0 + 90*o 1 + 26*o 2 + 44*o 5 + 144*o 6

theorem identity (z o : Histo) :
    slack z o + 84*(deg z + deg o) =
    156*mass z + 174*(mass z + mass o) + 2*(price z + price o) + 20*pairs o := by
  unfold slack deg price mass pairs
  omega

theorem equalityData (z o : Histo) (h : Nat)
    (few : h ≤ 10) (absent : mass z = 2*h) (size : mass z + mass o = 128)
    (edges : 492 ≤ deg z + deg o) (sixFace : price z + price o ≤ 3168)
    (threeFace : pairs o ≤ 480) :
    z 6 + o 6 = 16 ∧ z 5 + o 5 = 4 := by
  have eq := identity z o
  have exactData : slack z o = 0 ∧ h = 10 ∧ deg z + deg o = 492 ∧ pairs o = 480 := by omega
  obtain ⟨zero, nh, de, pa⟩ := exactData
  unfold slack at zero
  have vanish : z 0 = 0 ∧ z 1 = 0 ∧ z 2 = 0 ∧ z 3 = 0 ∧ z 4 = 0 ∧
      o 0 = 0 ∧ o 1 = 0 ∧ o 2 = 0 ∧ o 5 = 0 ∧ o 6 = 0 := by omega
  obtain ⟨a,b,c,d,e,f,g,i,j,k⟩ := vanish
  simp only [mass, deg, pairs, a,b,c,d,e,f,g,i,j,k,nh] at absent size de pa ⊢
  omega

/-- E counts the six horizontal directions in the chosen facet. -/
theorem trade (z o : Histo) (h E : Nat) (absent : mass z = 2*h)
    (size : mass z + mass o = 128) (edges : deg z + deg o = 2*E)
    (sixFace : price z + price o ≤ 3168) (threeFace : pairs o ≤ 480) :
    7*E ≤ 13*h+1592 := by
  have eq := identity z o
  omega

theorem oppositeAtEleven (E a b : Nat) (allEdges : E+a+b = 510)
    (ca : a ≤ 132) (cb : b ≤ 132) (tariff : 7*E ≤ 13*11+1592) :
    (a = 132 ∧ (b = 131 ∨ b = 132)) ∨ (b = 132 ∧ a = 131) := by omega

theorem facetTrade (E h f : Nat) (heavy : f+h=E+64) (cost : 7*E≤13*h+1592) :
    7*f ≤ 6*h+2040 := by omega

open Shore67
abbrev Layers := Bool → V → V
abbrev Site := Bool × V
def shore (l : Bool) (b : Fin 2) : List Site := (sites b).map (fun x => (l,x))
def allSites := shore false 0 ++ shore false 1 ++ shore true 0 ++ shore true 1
def count (G : Layers) (xs : List Site) (d : Nat) :=
  (xs.filter (fun x => wt (G x.1 x.2).val == d)).length
def histogram (G : Layers) (H : V → Bool) (holes : Bool) (d : Nat) :=
  count G (allSites.filter (fun x => H x.2 == holes)) d

private theorem portion (G : Layers) (H : V → Bool) (xs : List Site) (d : Nat) :
    count G (xs.filter (fun x => H x.2 == true)) d +
    count G (xs.filter (fun x => H x.2 == false)) d = count G xs d := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases he : H x.2 <;> cases hd : (wt (G x.1 x.2).val == d) <;>
      simp [count,he,hd] at * <;> omega

private theorem sixIff (v : V) : (wt v.val == 6) = (v.val == 63) := by native_decide +revert
private theorem fullCount (G : Layers) (l : Bool) (b : Fin 2) :
    count G (shore l b) 6 = (Fulls (G l) b).length := by
  simp [count,shore,Fulls,List.filter_map,sixIff, Function.comp_def]

private theorem fiveSite (G : Layers) (l : Bool) (b : Fin 2)
    (nz : 0 < count G (shore l b) 5) :
    ∃ y ∈ sites b.val, wt (G l y).val = 5 := by
  obtain ⟨x,hx⟩ := List.exists_mem_of_length_pos nz
  obtain ⟨hin, eq⟩ := List.mem_filter.mp hx
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hin
  exact ⟨y,hy,by simpa using eq⟩

private theorem shoreCap (G : Layers) (ok : ∀ l, SquareFree (G l)) (l : Bool) (b : Fin 2) :
    count G (shore l b) 6 ≤ 4 ∧
    (count G (shore l b) 6 = 4 → count G (shore l b) 5 = 0) := by
  rw [fullCount]
  refine ⟨fourMax _ (ok l) b, ?_⟩
  intro eq
  apply Classical.byContradiction
  intro nz
  obtain ⟨y,hy,hd⟩ := fiveSite G l b (by omega)
  have parity : wt y.val % 2 = b.val := by simpa using (List.mem_filter.mp hy).2
  have cap := fourNoFive _ (ok l) y hd
  rw [parity, eq] at cap
  omega

private theorem allCount (G : Layers) (d : Nat) :
    count G allSites d = count G (shore false 0) d + count G (shore false 1) d +
                         count G (shore true 0) d + count G (shore true 1) d := by
  simp [count,allSites,Nat.add_assoc]

/-- A normalized light-normal facet, represented by the actual six-bit masks of its two
    horizontal layers. The displayed face and degree budgets are the interface to
    the cited six-face inequalities and the seven-face incidence counting argument. -/
theorem eleven (G : Layers) (H : V → Bool) (ok : ∀ l, SquareFree (G l)) (h : Nat)
    (absent : mass (histogram G H true) = 2*h)
    (size : mass (histogram G H true) + mass (histogram G H false) = 128)
    (edges : 492 ≤ deg (histogram G H true) + deg (histogram G H false))
    (sixFace : price (histogram G H true) + price (histogram G H false) ≤ 3168)
    (threeFace : pairs (histogram G H false) ≤ 480) : 11 ≤ h := by
  apply Classical.byContradiction
  intro hn
  have data := equalityData _ _ h (by omega) absent size edges sixFace threeFace
  change count G _ 6 + count G _ 6 = 16 ∧ count G _ 5 + count G _ 5 = 4 at data
  rw [portion, portion, allCount G 6, allCount G 5] at data
  have a := shoreCap G ok false 0
  have b := shoreCap G ok false 1
  have c := shoreCap G ok true 0
  have d := shoreCap G ok true 1
  omega

#print axioms trade
#print axioms oppositeAtEleven
#print axioms facetTrade
#print axioms identity
#print axioms equalityData
#print axioms eleven
end Facet67
