import Forty82
namespace Split84
open Full62 Light71 Boundary69 QuarterCuts69 Forty82
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000
def blocked (a b : Nat) :=
  ∀ (g : Graph) (h i j : Axis) (s t : Bool),
    (h≠i ∧ h≠j ∧ i≠j) → Paper70.ProfileA g h → free g →
    joins g i h s=51 → joins g i j s=38 →
    (∀k,h≠k → i≠k → j≠k → 41≤joins g i k s) →
    holes g h i j s t=4 → holes g h i j s (!t)=9 →
    horizontal g h i j s t=a → horizontal g h i j s (!t)=b → False

private theorem split (v : List Nat) (k : Axis) (p : Nat→Bool) :
    ((half v k false).filter p).length + ((half v k true).filter p).length =
    (v.filter p).length := by
  induction v with
  | nil => rfl
  | cons x xs ih =>
    cases b : x.testBit k.val <;> cases q : p x <;>
      simp [half,List.filter_cons,b,q] at * <;> omega

private theorem capacity (x:Nat) (h:x<4) : cap x ≤95 := by
  have cases4 : x=0 ∨ x=1 ∨ x=2 ∨ x=3 := by omega
  rcases cases4 with a|a|a|a <;> subst x <;> decide

theorem sides (prev:Profile74.Finite)
    (f38:Facet80.checked 38) (f39:Facet80.low39) (last:Q481.last39)
    (term:Forty82.closed) (t99:blocked 99 109) (t100:blocked 100 108)
    (g:Graph) (ok:free g) (h i j:Axis) (s t:Bool)
    (ne:h≠i ∧ h≠j ∧ i≠j) (A:Paper70.ProfileA g h)
    (hs:joins g i h s=51) (ord:interior g h i s=246)
    (hj:joins g i j s=38)
    (price:∀ u,horizontal g h i j s u≤cap (holes g h i j s u))
    (max112:∀ u,horizontal g h i j s u≤112)
    (ch:∀k,h≠k → i≠k → j≠k → prices g h i j k s) :
    5≤holes g h i j s t ∧ holes g h i j s t≤8 := by
  have total (u:Bool) : holes g h i j s u + holes g h i j s (!u)=13 := by
    have x:=sideTotal g h i ne.1 s
    have y:=(row g h i j s u).trans (marginalEq g h i s)
    omega
  have low (u:Bool) : 5≤holes g h i j s u := by
    apply Classical.byContradiction
    intro bad
    have w:=total u
    have z:=interior_eq_shore g h i j s u ne
    unfold Boundary69.shore at z
    have x:=price u
    have y:=price (!u)
    have a:holes g h i j s u=4:=by
      by_cases q:holes g h i j s u < 4
      · have r:=capacity _ q
        have b:=max112 (!u)
        omega
      · omega
    have b:holes g h i j s (!u)=9 := by omega
    have other (k:Axis)(hk:h≠k)(ik:i≠k)(jk:j≠k):41≤joins g i k s:=by
      have r:=Q481.separate prev f38 f39 last g ok h i j k ne hk ik jk s A hs ord hj
      by_cases q:joins g i k s=40
      · have v:=Forty82.range prev f38 f39 last term g ok h i j k ne hk ik jk s A hs ord hj q
            (ch k hk ik jk) (!u)
        have v0:=(v false).2
        have v1:=(v true).2
        have vv:=split (loc h i j s (!u)) k (missing g h)
        unfold chamber at v0 v1
        unfold holes at b
        omega
      · omega
    rw [a] at x
    rw [b] at y
    change horizontal g h i j s u ≤100 at x
    change horizontal g h i j s (!u) ≤109 at y
    by_cases f: horizontal g h i j s u=99
    · exact t99 g h i j s u ne A ok hs hj other a b f (by omega)
    · exact t100 g h i j s u ne A ok hs hj other a b (by omega) (by omega)
  have w:=total t
  have a:=low t
  have b:=low (!t)
  omega
#print axioms sides
end Split84
