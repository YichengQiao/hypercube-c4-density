import Q481
namespace Forty82
open Full62 Light71 Boundary69 QuarterCuts69 Facet80
open Transfer63 (tot totalAdd permTotal)
set_option maxRecDepth 12000
set_option maxHeartbeats 2000000

def chamber (g : Graph) (h i j k : Axis) (s t u : Bool) :=
  ((half (loc h i j s t) k u).filter (missing g h)).length

def cells (g : Graph) (h i j k : Axis) (s t u : Bool) :=
  tot ((others h i j).filter (fun d => d != k))
    (fun d => tot (half (loc d i j s t) k u) (fun x => (on g x d).toNat))

private theorem splitLength (w : List Nat) (k : Axis) (u : Bool) (p : Nat→Bool) :
    ((half w k u).filter p).length + ((half w k (!u)).filter p).length =
    (w.filter p).length := by
  induction w with
  | nil => rfl
  | cons x xs ih =>
    cases u <;> cases b : x.testBit k.val <;> cases q : p x <;>
      simp [half,List.filter_cons,b,q] at * <;> omega

private theorem splitSum (w : List Nat) (k : Axis) (u : Bool) (p : Nat→Nat) :
    tot (half w k u) p + tot (half w k (!u)) p = tot w p := by
  induction w with
  | nil => rfl
  | cons x xs ih =>
    cases u <;> cases b : x.testBit k.val <;>
       simp [half,tot,List.filter_cons,b] at * <;> omega

theorem holesTotal (g : Graph) (h i j k : Axis) (s t u : Bool)
    (hi:h≠i) (hs:joins g i h s=51) :
    chamber g h i j k s t u + chamber g h i j k s t (!u) +
    (chamber g h i j k s (!t) u + chamber g h i j k s (!t) (!u))=13 := by
  have w:=sideTotal g h i hi s
  have r:=(row g h i j s t).trans (marginalEq g h i s)
  unfold chamber
  rw [splitLength,splitLength]
  unfold holes at r
  omega

private theorem parts (g : Graph) (h i j k : Axis) (s t u : Bool)
    (hk:h≠k) (ik:i≠k) (jk:j≠k) :
    horizontal g h i j s t = column g k i j s t +
      (cells g h i j k s t u + cells g h i j k s t (!u)) := by
  have member : ∀ d : Axis, d∈axes := by decide +kernel
  have nd : axes.Nodup := by decide +kernel
  have nd' : (others h i j).Nodup:=nd.filter _
  have mem : k ∈ others h i j := by simp [others,member,Ne.symm hk, Ne.symm ik, Ne.symm jk]
  unfold cells
  rw [← totalAdd]
  simp only [splitSum]
  unfold horizontal
  have eq := permTotal (others h i j) _ (List.perm_cons_erase mem)
    (fun d => column g d i j s t)
  rw [nd'.erase_eq_filter k] at eq
  exact eq

theorem cellsTotal (g : Graph) (h i j k : Axis) (s t u : Bool)
    (ne:h≠i ∧ h≠j ∧ i≠j) (hk:h≠k) (ik:i≠k) (jk:j≠k)
    (m:interior g h i s=246) (a:joins g i j s=38) (b:joins g i k s=40) :
    cells g h i j k s t u + cells g h i j k s t (!u) +
    (cells g h i j k s (!t) u + cells g h i j k s (!t) (!u))=168 := by
  have w := interior_eq_shore g h i j s t ne
  unfold Boundary69.shore at w
  have p:=parts g h i j k s t u hk ik jk
  have q:=parts g h i j k s (!t) u hk ik jk
  have r : column g k i j s t + column g k i j s (!t)=joins g i k s :=
    splitSum (half (lows k) i s) j t _
  omega

theorem localPrice (x : Nat) :
    D x ≤ 36+2*x ∧ (34+2*x<D x → 2≤x ∧ x≤4) := by
  unfold D
  omega

#print axioms holesTotal
#print axioms cellsTotal
#print axioms localPrice

def prices (g : Graph) (h i j k : Axis) (s : Bool) : Prop :=
  ∀ t u, cells g h i j k s t u ≤ D (chamber g h i j k s t u)

def tight (g : Graph) (h i j k : Axis) (s : Bool) : Prop :=
  ∀ t u, cells g h i j k s t u = D (chamber g h i j k s t u)

/-- External matching input on the tight cases only. -/
def closed :=
  ∀ g h i j k s, h≠j → i≠j → h≠k → i≠k → j≠k →
    Columns73.data g h i s → interior g h i s=246 →
    joins g i j s=38 → joins g i k s=40 →
    (∀ l, h≠l → i≠l → j≠l → 40≤joins g i l s) →
    tight g h i j k s →
    Joint73.Refutation (Frame72.board g h i s) 85 [] [] []

theorem range (prev:Profile74.Finite)
    (f38:Facet80.checked 38) (f39:Facet80.low39) (last:Q481.last39) (term:closed)
    (g:Graph) (ok:free g) (h i j k:Axis) (ne:h≠i ∧ h≠j ∧ i≠j)
    (hk:h≠k) (ik:i≠k) (jk:j≠k) (s:Bool) (A:Paper70.ProfileA g h)
    (heavy:joins g i h s=51) (p:interior g h i s=246)
    (a:joins g i j s=38) (b:joins g i k s=40)
    (bound:prices g h i j k s) (t u : Bool) :
    2≤chamber g h i j k s t u ∧ chamber g h i j k s t u≤4 := by
  have rest (l : Axis) (hl:h≠l) (il:i≠l) (jl:j≠l) :=
    Q481.separate prev f38 f39 last g ok h i j l ne hl il jl s A heavy p a
  have non : ¬tight g h i j k s := fun eq =>
    Joint73.physical g ok h i ne.1 s A heavy
      (term g h i j k s ne.2.1 ne.2.2 hk ik jk
        (Columns73.actual g ok h i ne.1 s A heavy).1 p a b rest eq)
  have x:=holesTotal g h i j k s t u ne.1 heavy
  have y:=cellsTotal g h i j k s t u ne hk ik jk p a b
  have a0:=bound t u
  have a1:=bound t (!u)
  have a2:=bound (!t) u
  have a3:=bound (!t) (!u)
  have b0:=localPrice (chamber g h i j k s t u)
  have b1:=(localPrice (chamber g h i j k s t (!u))).1
  have b2:=(localPrice (chamber g h i j k s (!t) u)).1
  have b3:=(localPrice (chamber g h i j k s (!t) (!u))).1
  apply b0.2
  apply Classical.byContradiction
  intro bad
  apply non
  intro t' u'
  have wrap (e f : Bool) : f=e ∨ f=(!e) := by cases e <;> cases f <;> decide
  rcases wrap t t' with h1 | h1 <;> rcases wrap u u' with h2 | h2 <;>
     rw [h1,h2] <;> omega
#print axioms range
end Forty82
