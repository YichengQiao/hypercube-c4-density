import Farkas62
import Std
namespace Hull64

abbrev Word := Nat × Nat
/-- The two packed bitmasks indicate occupied once-or-more and twice. -/
def occupancy (w : Word) (j : Nat) : Int :=
  (if w.1.testBit j then 1 else 0) + (if w.2.testBit j then 1 else 0)

structure Slot where
  orbit : Nat
  localIdx : Nat
  price : Int
  deriving Repr, Inhabited, DecidableEq

structure Cell where
  table : List Word
  slots : List Slot
  cap : Int
  deriving Repr, Inhabited

def value (ts : List Slot) (w : Word) : Int :=
  (ts.map (fun t => t.price * occupancy w t.localIdx)).sum

def asRow (c : Cell) : Farkas62.Row :=
  ⟨c.slots.map (fun t => (t.orbit,t.price)),4*c.cap,1⟩

def checkCell (c : Cell) : Bool :=
  c.table.all (fun w => decide (value c.slots w ≤ c.cap))

/-- For a chosen saturation cell in a physical graph, restricting each of the
    four period translates yields four table words. Their slotwise counts sum
    to the single orbit variable. No graph symmetry is imposed here. -/
def Admits (x : Nat → Int) (c : Cell) : Prop :=
  ∃ a ∈ c.table, ∃ b ∈ c.table, ∃ d ∈ c.table, ∃ e ∈ c.table,
    ∀ s ∈ c.slots, x s.orbit = occupancy a s.localIdx + occupancy b s.localIdx +
                                occupancy d s.localIdx + occupancy e s.localIdx

private theorem dotFour (ts : List Slot) (x : Nat → Int) (a b d e : Word)
    (h : ∀ s ∈ ts, x s.orbit = occupancy a s.localIdx + occupancy b s.localIdx +
                                  occupancy d s.localIdx + occupancy e s.localIdx) :
    Farkas62.dot x (ts.map (fun t => (t.orbit,t.price))) =
      value ts a + value ts b + value ts d + value ts e := by
  induction ts with
  | nil => simp [Farkas62.dot,value]
  | cons s tail ih =>
    have head := h s (by simp)
    have rec := ih (fun t ht => h t (by simp [ht]))
    change s.price*x s.orbit + Farkas62.dot x _ =
      (s.price*occupancy a s.localIdx + value tail a) +
      (s.price*occupancy b s.localIdx + value tail b) +
      (s.price*occupancy d s.localIdx + value tail d) +
      (s.price*occupancy e s.localIdx + value tail e)
    rw [head,rec,Int.mul_add,Int.mul_add,Int.mul_add]
    omega

theorem cellBound (x : Nat → Int) (c : Cell) (h : Admits x c)
    (hc : checkCell c = true) : Farkas62.rowValue x (asRow c) ≤ (asRow c).rhs := by
  obtain ⟨a,ha,b,hb,d,hd,e,he,rel⟩ := h
  have upper (w : Word) (hw : w ∈ c.table) : value c.slots w ≤ c.cap := by
    exact of_decide_eq_true ((List.all_eq_true.mp hc) w hw)
  have p := upper a ha; have q := upper b hb; have r := upper d hd; have s := upper e he
  change Farkas62.dot x (c.slots.map (fun t => (t.orbit,t.price))) ≤ 4*c.cap
  rw [dotFour c.slots x a b d e rel]
  omega

def feasible (base : List Farkas62.Row) (groups : List Farkas62.Group)
    (cells : List Cell) (x : Nat → Int) : Prop :=
  Farkas62.Feasible base groups x ∧ ∀ c ∈ cells, Admits x c

theorem exclude (base : List Farkas62.Row) (groups : List Farkas62.Group)
    (cells : List Cell) (ht : cells.all checkCell = true)
    (hm : Farkas62.check (base ++ cells.map asRow) groups = true)
    (x : Nat → Int) : ¬feasible base groups cells x := by
  rintro ⟨⟨rows,box⟩,hw⟩
  apply Farkas62.refute _ _ hm x
  refine ⟨?_,box⟩
  intro r mem
  rcases List.mem_append.mp mem with h | h
  · exact rows r h
  · rcases List.mem_map.mp h with ⟨c,hc,rfl⟩
    exact cellBound x c (hw c hc) (List.all_eq_true.mp ht c hc)

#print axioms exclude
end Hull64

