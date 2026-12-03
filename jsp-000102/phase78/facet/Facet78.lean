import Facet77
namespace Facet78
open Light71 Boundary69 QuarterCuts69 Full62
open Transfer63 (tot totalAdd)
set_option maxHeartbeats 1000000

def oddCount (g:Graph) (h i j:Axis) (s:Bool) :=
  tot (others h i j) (fun d => joins g i d s % 2)

private theorem parity (xs : List Axis) (f:Axis→Nat) :
    tot xs (fun d=>f d%2)%2 = tot xs f%2 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [tot,List.map_cons,List.sum_cons] at *
    omega

private theorem halves (xs:List Nat) (i:Axis) (f:Nat→Nat) :
    tot (half xs i true) f + tot (half xs i false) f = tot xs f := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases q : x.testBit i.val <;>
      simp [tot,half,List.filter_cons,q] at * <;> omega

theorem odd (g:Graph) (h i j:Axis) (ne:h≠i ∧ h≠j ∧ i≠j)
    (s:Bool) (p:interior g h i s=247) (q:joins g i j s=38) :
    oddCount g h i j s % 2 = 1 := by
  have hs:=interior_eq_shore g h i j s true ne
  have eqn : horizontal g h i j s true + horizontal g h i j s false =
      tot (others h i j) (fun d => joins g i d s) := by
    unfold horizontal
    rw [←totalAdd]
    apply congrArg List.sum
    apply List.map_congr_left
    intro d _
    exact halves (half (lows d) i s) j (fun x => (on g x d).toNat)
  unfold Boundary69.shore at hs
  simp only [Bool.not_true] at hs
  unfold oddCount
  rw [parity]
  omega

/-- External matching input for the five quota patterns only. -/
def checked :=
  ∀ g h i j s t, h≠j → i≠j → Columns73.data g h i s →
    interior g h i s=247 → joins g i j s=38 →
    holes g h i j s t=6 → holes g h i j s (!t)=7 →
    (horizontal g h i j s t,horizontal g h i j s (!t))∈Facet76.options →
    (∀ d∈others h i j,40≤joins g i d s) →
    (∀ d∈others h i j, ∀ e∈others h i j, d≠e →
      joins g i d s≤43 ∨ joins g i e s≤43) →
    oddCount g h i j s=1 →
    Joint73.Refutation (Frame72.board g h i s) 85 [] [] []

theorem threeOdd (prev : Profile74.Finite)
    (four:Facet76.checked 4 100 109) (five:Facet76.checked 5 101 108)
    (cap:Facet77.chamberInput) (older:Facet77.checked) (cases:checked)
    (g:Graph) (ok:free g) (h i j:Axis) (ne:h≠i ∧ h≠j ∧ i≠j)
    (s:Bool) (A:Paper70.ProfileA g h) (heavy:joins g i h s=51)
    (p:interior g h i s=247) (q:joins g i j s=38) :
    3≤oddCount g h i j s := by
  have parr:=odd g h i j ne s p q
  obtain ⟨t,k,l,opts⟩:=Facet76.split prev four five g ok h i j ne s A heavy p q
  obtain ⟨lo,up⟩:=Facet77.frontier prev four five cap older g ok h i j ne s A heavy p q
  have info:=(Columns73.actual g ok h i ne.1 s A heavy).1
  have bad: oddCount g h i j s ≠ 1 := fun b =>
    Joint73.physical g ok h i ne.1 s A heavy
      (cases g h i j s t ne.2.1 ne.2.2 info p q k l opts lo up b)
  omega
def excluded : List (List Nat) := [[40,40,42,42,45],[40,40,42,43,44],
  [40,41,42,42,44],[40,42,42,42,43],[41,42,42,42,42]]
def pending : List (List Nat) := [[40,40,41,43,45],
  [40,40,43,43,43],
  [40,41,41,42,45],
  [40,41,41,43,44],
  [40,41,42,43,43],
  [41,41,41,41,45],
  [41,41,41,42,44],
  [41,41,41,43,43],
  [41,41,42,42,43]]

private def parityList (a b c d e : Nat) : List (List Nat) :=
  if a%2+b%2+c%2+d%2+e%2 = 1 then excluded else pending

private theorem small : ∀ i j k l : Fin 4,
    let a:=i.val+40; let b:=j.val+40; let c:=k.val+40; let d:=l.val+40
    let e:=209-(a+b+c+d)
    a≤b → b≤c → c≤d → d≤e → e≤45 →
    [a,b,c,d,e]∈parityList a b c d e := by
  decide +kernel

theorem sortedCover (a b c d e : Nat) (lo : 40≤a) (ab : a≤b) (bc : b≤c)
    (cd : c≤d) (de : d≤e) (hi : d≤43) (top : e≤45) (sum : a+b+c+d+e=209) :
    [a,b,c,d,e]∈(if a%2+b%2+c%2+d%2+e%2=1 then excluded else pending) := by
  have v:=small ⟨a-40,by omega⟩ ⟨b-40,by omega⟩ ⟨c-40,by omega⟩ ⟨d-40,by omega⟩
  dsimp only at v
  rw [show a-40+40=a by omega,show b-40+40=b by omega,
      show c-40+40=c by omega,show d-40+40=d by omega,
      show 209-(a+b+c+d)=e by omega] at v
  exact v ab bc cd de top
#print axioms sortedCover
#print axioms odd
#print axioms threeOdd
end Facet78
