import Quarter69
namespace Opposite70
open Quarter69
set_option maxRecDepth 14000
abbrev Row := Fin 41
def data := (((include_str "patterns.txt").splitOn "\n").filter (· != "")).map
  (fun row=>((row.splitOn " ").map String.toNat!).toArray) |>.toArray
def word (r : Row) (j : Nat) := data[r.val]![j]!
def across (r : Row) (side : Bool) (x : V) := (word r (35+3*side.toNat)).testBit x.val
def joins (r : Row) (side layer : Bool) (x : V) :=
  (word r (36+3*side.toNat+layer.toNat)).testBit x.val
def room (r : Row) (heavy : V → Bool) : Graph where
  on layer i x :=
    let t:=2^i.val
    (word r (25 + 5*layer.toNat + i.val)).testBit (x.val%t+(x.val/(2*t))*t)
  cross := heavy
def blocked (r : Row) (side : Bool) (x : V) :=
  across r side x && joins r side false x && joins r side true x
def allowed (r : Row) (x : V) := !(blocked r false x || blocked r true x)
def clean (r : Row) (heavy : V→Bool) : Prop :=
  ∀ side x, ¬(heavy x=true ∧ across r side x=true ∧
                joins r side false x=true ∧ joins r side true x=true)

/-- In the exceptional row filling all permitted positions closes a real square. -/
theorem checked (r : Row) :
    let q:=room r (allowed r)
    vertical q≤10 ∨ (vertical q=11 ∧ ¬Free q) := by
  unfold Free
  native_decide +revert

private theorem le (xs : List α) (a b : α→Nat) (h : ∀x∈xs,a x≤b x) :
    sumOn xs a≤sumOn xs b:=by
  induction xs with
  |nil=>exact Nat.le_refl _
  |cons x xs ih=>exact Nat.add_le_add (h x (by simp)) (ih fun y hy=>h y (by simp [hy]))
private theorem equal (xs : List α) (f g : α→Nat) (p : ∀x∈xs,f x≤g x)
    (eq : sumOn xs f=sumOn xs g) : ∀x∈xs,f x=g x := by
  induction xs with
  |nil=>simp
  |cons x xs ih=>
    have a:=p x (by simp)
    have c : ∀y∈xs,f y≤g y :=fun y hy=>p y (by simp [hy])
    have b:=le xs f g c
    change f x+sumOn xs f=g x+sumOn xs g at eq
    intro y hy
    rcases List.mem_cons.mp hy with rfl|hy
    · omega
    · exact ih c (by omega) y hy

private theorem includeBit (r : Row) (g : V→Bool) (f : clean r g) (x : V) :
    (g x).toNat ≤ (allowed r x).toNat:=by
  cases hg:g x
  · exact Nat.zero_le _
  · have t (side : Bool) : blocked r side x=false:=by
      have e:=f side x
      unfold blocked
      simp only [hg,true_and] at e
      cases a:across r side x <;> cases b:joins r side false x <;>
        cases c:joins r side true x <;> simp_all
    simp [allowed,t]

private theorem bitEq (a b : Bool) (eq : a.toNat=b.toNat): a=b:=by
  cases a <;> cases b <;> simp_all
private theorem member (x : V) : x∈List.finRange 32 := by decide +revert +kernel

/-- For arbitrary 32 true heavy bits of the opposite room. -/
theorem bound (r : Row) (g : V→Bool) (s : Free (room r g)) (f : clean r g) :
    vertical (room r g)≤10:=by
  have point:=includeBit r g f
  have n : vertical (room r g) ≤ vertical (room r (allowed r)) :=
    le (List.finRange 32) _ _ fun x _=>point x
  rcases checked r with q|⟨q,k⟩
  · exact Nat.le_trans n q
  · by_cases enough : vertical (room r g) ≤10
    · exact enough
    · have eq : vertical (room r g) = vertical (room r (allowed r)):=by omega
      have exactBits:=equal (List.finRange 32) (fun x=>(g x).toNat)
        (fun x=>(allowed r x).toNat) (fun x _=>point x) eq
      have same : g=allowed r:=funext fun x=>bitEq _ _ (exactBits x (member x))
      rw [same] at s
      exact False.elim (k s)

def BadCompletion := ∃ (r : Row) (g : V→Bool),
  Free (room r g) ∧ clean r g ∧ vertical (room r g)=11
theorem excludes : ¬ BadCompletion:=by
  rintro ⟨r,g,s,f,e⟩
  have z:=bound r g s f
  omega

#print axioms checked
#print axioms bound
#print axioms excludes
end Opposite70
