import Joint72
import Light71

namespace Frame72
open Charge72 Joint72 Full62 QuarterCuts69
open Boundary69 (joins)
open Light71 (interior)
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

def pairBase (h i : Axis) := half (lows i) h false
def move (d : Axis) (s : Bool) (x : Nat) := if s then step x d else x
def bit (g : Graph) (d : Axis) (turn : Nat → Nat) : Mask :=
  fun x => on g (turn x) d

def common (g : Graph) (d other : Axis) (turn : Nat → Nat) : Rel :=
  fun a b => ∃ j : Axis, d≠j ∧ other≠j ∧ turn a < 256 ∧ turn b = step (turn a) j ∧
    on g (turn a) j=true ∧ on g (step (turn a) d) j=true

def board (g : Graph) (h i : Axis) (s : Bool) : Constraints :=
  ⟨pairBase h i, bit g h (move i s), common g i h (move h false),
    common g i h (move h true), common g h i (move i (!s))⟩

theorem independent (g : Graph) (sq : free g) (d other : Axis) (turn : Nat → Nat) :
    respects (common g d other turn) (bit g d turn) := by
  intro a b e ha
  obtain ⟨j,ne,_,small,stepB,u,v⟩ := e
  have forbid:=sq _ small d j ne
  cases ht:bit g d turn b
  · rfl
  · unfold bit at ht
    rw [stepB] at ht
    exact (forbid ⟨ha,u,v,ht⟩).elim

theorem square (g : Graph) (sq : free g) (h i : Axis) (ne : h≠i) (s : Bool) :
    compatible (pairBase h i) (bit g h (move i s))
      (bit g i (move h false)) (bit g i (move h true)) (bit g h (move i (!s))) := by
  intro x hx
  have small : x<256 := List.mem_range.mp (List.mem_filter.mp (List.mem_filter.mp hx).1).1
  have f:=sq x small h i ne
  cases s <;> cases u:on g x h <;> cases v:on g x i <;>
    cases a:on g (step x h) i <;> cases b:on g (step x i) h <;>
    simp [inter,both,bit,move,u,v,a,b] at f ⊢

private theorem nearMap (h i : Axis) (hi : h≠i) (s : Bool) :
    ((pairBase h i).map (move i s)).Perm (half (lows h) i s) := by native_decide +revert

private theorem joinMap (h i : Axis) (hi : h≠i) :
    ((pairBase h i).map (move h false) ++ (pairBase h i).map (move h true)).Perm (lows i) := by
  native_decide +revert

theorem side (g : Graph) (h i : Axis) (hi : h≠i) (s : Bool) :
    weight (pairBase h i) (bit g h (move i s)) = joins g i h s := by
  have p:=Transfer63.permTotal _ _ (nearMap h i hi s) (fun x=>(on g x h).toNat)
  simpa only [Transfer63.tot,List.map_map,Function.comp_def,weight,bit,joins] using p

theorem across (g : Graph) (h i : Axis) (hi : h≠i) :
    weight (pairBase h i) (bit g i (move h false)) +
    weight (pairBase h i) (bit g i (move h true)) = Physical66.direction g i := by
  have add (a b : List Nat) : (a++b).sum = a.sum + b.sum := by
    induction a with
    | nil => simp
    | cons x l ih => simp only [List.cons_append,List.sum_cons,ih];omega
  have p:=Transfer63.permTotal _ _ (joinMap h i hi) (fun x=>(on g x i).toNat)
  simpa only [Transfer63.tot,List.map_append,List.map_map,Function.comp_def,add,weight,bit,
    Physical66.direction,lows] using p

def partialFree (g : Graph) (h i : Axis) (s : Bool) : Prop :=
  ∀ x<256, ∀ a b : Axis, a≠b → a≠i → b≠i →
    (x.testBit i.val=s ∨ (a≠h ∧ b≠h)) →
    ¬(on g x a=true ∧ on g x b=true ∧ on g (step x a) b=true ∧ on g (step x b) a=true)

/-- Input needs the ordinary sheets and near designated edges only.
    It does not impose a single square or cardinality involving the unknown join sets. -/
def horizontalData (g : Graph) (h i : Axis) (s : Bool) :=
  h≠i ∧ partialFree g h i s ∧ joins g i h s=52 ∧
    (∀ d, d≠h → d≠i → Physical66.direction g d=85)

theorem actual (g : Graph) (sq : free g) (h i : Axis) (hi : h≠i) (s : Bool)
    (prof : Paper70.ProfileA g h) (holes : Relabel67.holeCount g h i s=12) :
    horizontalData g h i s ∧ legal (board g h i s) 85
      (bit g i (move h false)) (bit g i (move h true)) (bit g h (move i (!s))) := by
  have first:=Light71.sideTotal g h i hi s
  have last:=Light71.sideTotal g h i hi (!s)
  have sum:=Light71.sumHoles g h i hi s
  have heavy:=prof.1
  have isi:=prof.2 i (Ne.symm hi)
  have hd : horizontalData g h i s := ⟨hi,fun x b a d ne _ _ _=>sq x b a d ne,by omega,
    fun d dh _ => prof.2 d dh⟩
  refine ⟨hd,square g sq h i hi s,independent g sq i h _,independent g sq i h _,
          independent g sq h i _,?_,?_⟩
  · simp only [board,across g h i hi,isi,Nat.le_refl]
  · simp only [board,side g h i hi]
    omega

#print axioms independent
#print axioms square
#print axioms actual
end Frame72
