import Facet76

namespace Facet77
open Full62 Light71 Boundary69 QuarterCuts69
open Transfer63 (tot totalAdd permTotal)
set_option maxRecDepth 5800
set_option maxHeartbeats 1500000

def cap5 (n : Nat) := min (32+4*n) (min (40+n-n%2) 48)
def pins (g : Graph) (h i j d : Axis) (s t b : Bool) :=
  ((half (loc h i j s t) d b).filter (missing g h)).length
def room (g : Graph) (h i j d : Axis) (s t b : Bool) :=
  tot ((others h i j).filter (fun k=>k != d)) fun k =>
    tot (half (loc k i j s t) d b) fun x => (on g x k).toNat

/-- Physical chamber bound. Its paper proof uses the Q5 and Q4 ceilings
    and the even-column property at 56. -/
def chamberInput :=
  ∀ (g : Graph), free g → ∀ h i j, h≠i ∧ h≠j ∧ i≠j →
    ∀ d∈others h i j, ∀ s t b, room g h i j d s t b≤cap5 (pins g h i j d s t b)

private theorem halves (xs : List Nat) (i : Axis) (s : Bool) (f : Nat→Nat) :
    tot (half xs i s) f + tot (half xs i (!s)) f = tot xs f := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases s <;> cases q : x.testBit i.val <;>
      simp [tot,half,List.filter_cons,q] at * <;> omega

private theorem masks (xs : List Nat) (d : Axis) (f : Nat→Bool) :
    ((half xs d false).filter f).length+((half xs d true).filter f).length=
      (xs.filter f).length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases q:x.testBit d.val <;> cases z:f x <;>
      simp [half,List.filter_cons,q,z] at * <;> omega

theorem partition (g : Graph) (h i j d : Axis) (s t : Bool) (hd:d∈others h i j) :
    horizontal g h i j s t=column g d i j s t+room g h i j d s t false+room g h i j d s t true := by
  have nd:axes.Nodup:=by decide +kernel
  have nd':(others h i j).Nodup:=nd.filter _
  have a:=permTotal (others h i j) _ (List.perm_cons_erase hd) (fun k=>column g k i j s t)
  rw [nd'.erase_eq_filter d] at a
  let l:=(others h i j).filter (fun k=>k != d)
  change horizontal g h i j s t=column g d i j s t+tot l _ at a
  have b : room g h i j d s t false+room g h i j d s t true =
      tot l (fun k=>column g k i j s t) := by
    unfold room
    rw [←totalAdd]
    exact congrArg List.sum (List.map_congr_left (l:=l) (fun k _=>halves _ d false _))
  rw [a,←b,Nat.add_assoc]

private theorem prices : ∀ n : Fin 8,
    (n.val≤6 → cap5 n.val+cap5 (6-n.val)≤84) ∧
    cap5 n.val+cap5 (7-n.val)≤86 := by decide +kernel

theorem unique (cost:chamberInput) (g:Graph) (ok:free g) (h i j:Axis)
    (ne:h≠i ∧ h≠j ∧ i≠j) (s t:Bool)
    (k:holes g h i j s t=6) (l:holes g h i j s (!t)=7)
    (p:interior g h i s=247) (q:joins g i j s=38) :
    ∀ d∈others h i j, 39≤joins g i d s := by
  intro d hd
  have price (a:Bool) (m:holes g h i j s a=6 ∨ holes g h i j s a=7) :
      horizontal g h i j s a≤column g d i j s a+72+2*holes g h i j s a:=by
    have u:=cost g ok h i j ne d hd s a false
    have v:=cost g ok h i j ne d hd s a true
    have sum:=partition g h i j d s a hd
    have balance : pins g h i j d s a false+pins g h i j d s a true=holes g h i j s a :=
      masks _ d _
    have sharp:=prices ⟨pins g h i j d s a false,by omega⟩
    dsimp only at sharp
    rcases m with r|r
    · have y:=sharp.1 (by omega)
      rw [show 6-pins g h i j d s a false=pins g h i j d s a true by omega] at y
      omega
    · rw [show 7-pins g h i j d s a false=pins g h i j d s a true by omega] at sharp
      omega
  have a:=price t (.inl k)
  have b:=price (!t) (.inr l)
  have both : column g d i j s t + column g d i j s (!t) = joins g i d s :=
    halves _ j t _
  have e:=interior_eq_shore g h i j s t ne
  unfold Boundary69.shore at e
  omega

def forbidden (g:Graph) (h i j:Axis) (s:Bool) :=
  (∃ d∈others h i j, joins g i d s=39) ∨
  (∃ d∈others h i j, ∃ e∈others h i j, d≠e ∧
    44≤joins g i d s ∧ 44≤joins g i e s)

/-- External matching coverage of the restricted quota patterns. -/
def checked :=
  ∀ g h i j s t, h≠j → i≠j → Columns73.data g h i s →
    interior g h i s=247 → joins g i j s=38 →
    holes g h i j s t=6 → holes g h i j s (!t)=7 →
    (horizontal g h i j s t,horizontal g h i j s (!t))∈Facet76.options →
    (∀ d∈others h i j,39≤joins g i d s) →
    forbidden g h i j s →
    Joint73.Refutation (Frame72.board g h i s) 85 [] [] []

theorem frontier (prev : Profile74.Finite)
    (four:Facet76.checked 4 100 109) (five:Facet76.checked 5 101 108)
    (cap:chamberInput) (cases:checked)
    (g:Graph) (ok:free g) (h i j:Axis) (ne:h≠i ∧ h≠j ∧ i≠j)
    (s:Bool) (A:Paper70.ProfileA g h) (heavy:joins g i h s=51)
    (p:interior g h i s=247) (q:joins g i j s=38) :
    (∀ d∈others h i j,40≤joins g i d s) ∧
    ∀ d∈others h i j, ∀ e∈others h i j, d≠e →
      joins g i d s≤43 ∨ joins g i e s≤43 := by
  obtain ⟨t,k,l,opts⟩:=Facet76.split prev four five g ok h i j ne s A heavy p q
  have lower:=unique cap g ok h i j ne s t k l p q
  have info:=(Columns73.actual g ok h i ne.1 s A heavy).1
  have no:¬ forbidden g h i j s := fun bad =>
    Joint73.physical g ok h i ne.1 s A heavy
      (cases g h i j s t ne.2.1 ne.2.2 info p q k l opts lower bad)
  constructor
  · intro d hd
    have a:=lower d hd
    have b:joins g i d s ≠39:=fun eq=>no (.inl ⟨d,hd,eq⟩)
    omega
  · intro d hd e he diff
    have b:¬(44≤joins g i d s ∧ 44≤joins g i e s):=
      fun both=>no (.inr ⟨d,hd,e,he,diff,both⟩)
    omega

#print axioms unique
#print axioms frontier
end Facet77
