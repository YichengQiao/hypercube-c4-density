import Forty82
namespace Five83
open Full62 Light71 Boundary69 QuarterCuts69 Forty82
set_option maxRecDepth 10000

def tails (g : Graph) (h i j : Axis) (s : Bool) :=
  ∀l, h≠l → i≠l → j≠l → 40≤joins g i l s ∧ joins g i l s%2=0

/-- Each of the two separate physical census obligations. -/
def blocked (a b : Nat) :=
  ∀ (g : Graph) (h i j : Axis) (s t : Bool),
    (h≠i ∧ h≠j ∧ i≠j) → Paper70.ProfileA g h → free g →
    joins g i h s=51 → joins g i j s=38 → tails g h i j s →
    holes g h i j s t=5 → holes g h i j s (!t)=8 →
    horizontal g h i j s t=a → horizontal g h i j s (!t)=b → False

private theorem split (v : List Nat) (k : Axis) (p : Nat→Bool) :
    ((half v k false).filter p).length + ((half v k true).filter p).length =
    (v.filter p).length := by
  induction v with
  | nil => rfl
  | cons x xs ih =>
    cases b : x.testBit k.val <;> cases q : p x <;>
      simp [half,List.filter_cons,b,q] at * <;> omega

theorem sixSeven (t100:blocked 100 108) (t101:blocked 101 107)
    (g:Graph) (ok:free g) (h i j k:Axis) (s t:Bool)
    (ne:h≠i ∧ h≠j ∧ i≠j) (A:Paper70.ProfileA g h)
    (hs:joins g i h s=51) (ord:interior g h i s=246)
    (hj:joins g i j s=38) (tail:tails g h i j s)
    (price:∀ u,horizontal g h i j s u≤cap (holes g h i j s u))
    (ch:∀ u v,chamber g h i j k s u v≤4) :
    holes g h i j s t=6 ∨ holes g h i j s t=7 := by
  have hp (u:Bool) : holes g h i j s u ≤8 := by
    have x:=ch u false
    have y:=ch u true
    have w:=split (loc h i j s u) k (missing g h)
    unfold chamber at x y
    unfold holes
    omega
  have total (u:Bool) : holes g h i j s u + holes g h i j s (!u)=13 := by
    have x:=sideTotal g h i ne.1 s
    have y:=(row g h i j s u).trans (marginalEq g h i s)
    omega
  have five (u:Bool) (a:holes g h i j s u=5) : False := by
    have w:=total u
    have b:holes g h i j s (!u)=8 := by omega
    have x:=price u
    have y:=price (!u)
    rw [a] at x
    rw [b] at y
    change horizontal g h i j s u ≤101 at x
    change horizontal g h i j s (!u) ≤108 at y
    have z:=interior_eq_shore g h i j s u ne
    unfold Boundary69.shore at z
    by_cases f: horizontal g h i j s u=100
    · exact t100 g h i j s u ne A ok hs hj tail a b f (by omega)
    · exact t101 g h i j s u ne A ok hs hj tail a b (by omega) (by omega)
  have w:=total t
  have x:=hp t
  have y:=hp (!t)
  have f:holes g h i j s t≠5 :=five t
  have r:holes g h i j s (!t)≠5 :=five (!t)
  omega
#print axioms sixSeven

def extreme (g : Graph) (h i j : Axis) (s : Bool) :=
  ∀l, h≠l → i≠l → j≠l → joins g i l s=40 ∨ joins g i l s=44

def blocked6 (a b : Nat) :=
  ∀ (g : Graph) (h i j : Axis) (s t : Bool),
    (h≠i ∧ h≠j ∧ i≠j) → Paper70.ProfileA g h → free g →
    joins g i h s=51 → joins g i j s=38 → extreme g h i j s →
    holes g h i j s t=6 → holes g h i j s (!t)=7 →
    horizontal g h i j s t=a → horizontal g h i j s (!t)=b → False

theorem twoTotals (t101:blocked6 101 107) (t102:blocked6 102 106)
    (g:Graph) (ok:free g) (h i j:Axis) (s t:Bool)
    (ne:h≠i ∧ h≠j ∧ i≠j) (A:Paper70.ProfileA g h)
    (hs:joins g i h s=51) (ord:interior g h i s=246)
    (hj:joins g i j s=38) (tail:extreme g h i j s)
    (price:∀ u,horizontal g h i j s u≤cap (holes g h i j s u))
    (a:holes g h i j s t=6) :
    (horizontal g h i j s t=103 ∧ horizontal g h i j s (!t)=105) ∨
    (horizontal g h i j s t=104 ∧ horizontal g h i j s (!t)=104) := by
  have w:=sideTotal g h i ne.1 s
  have r:=(row g h i j s t).trans (marginalEq g h i s)
  have b:holes g h i j s (!t)=7 := by omega
  have x:=price t
  have y:=price (!t)
  rw [a] at x
  rw [b] at y
  change horizontal g h i j s t ≤104 at x
  change horizontal g h i j s (!t) ≤107 at y
  have z:=interior_eq_shore g h i j s t ne
  unfold Boundary69.shore at z
  by_cases f: horizontal g h i j s t=101
  · exact False.elim (t101 g h i j s t ne A ok hs hj tail a b f (by omega))
  by_cases e: horizontal g h i j s t=102
  · exact False.elim (t102 g h i j s t ne A ok hs hj tail a b e (by omega))
  omega
#print axioms twoTotals

theorem noExtreme (u:blocked 100 108) (v:blocked 101 107)
    (a:blocked6 101 107) (b:blocked6 102 106) (c:blocked6 103 105) (d:blocked6 104 104)
    (g:Graph) (ok:free g) (h i j k:Axis) (s:Bool)
    (ne:h≠i ∧ h≠j ∧ i≠j) (A:Paper70.ProfileA g h)
    (hs:joins g i h s=51) (ord:interior g h i s=246)
    (hj:joins g i j s=38) (price:∀ t,horizontal g h i j s t≤cap (holes g h i j s t))
    (ch:∀ t e,chamber g h i j k s t e≤4) :
    ¬ extreme g h i j s := by
  intro ext
  have tail: tails g h i j s:=by
    intro l hl il jl
    rcases ext l hl il jl with h1|h1 <;> omega
  have w:=sideTotal g h i ne.1 s
  have contra (t:Bool) (ht:holes g h i j s t=6) : False := by
    have r:=(row g h i j s t).trans (marginalEq g h i s)
    have z:holes g h i j s (!t)=7 := by omega
    rcases twoTotals a b g ok h i j s t ne A hs ord hj ext price ht with p | p
    · exact c g h i j s t ne A ok hs hj ext ht z p.1 p.2
    · exact d g h i j s t ne A ok hs hj ext ht z p.1 p.2
  rcases sixSeven u v g ok h i j k s false ne A hs ord hj tail price ch with h1|h1
  · exact contra false h1
  · have r:=(row g h i j s false).trans (marginalEq g h i s)
    simp only [Bool.not_false] at r
    exact contra true (by omega)
#print axioms noExtreme
end Five83
