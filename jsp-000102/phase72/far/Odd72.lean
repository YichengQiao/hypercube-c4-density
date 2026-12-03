import Bridge68

namespace Odd72
open LocalCaps63 Holes68 Holes68.Physical
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

abbrev Vector := Nat → Nat
def heavy (h : Nat) := ((List.range 64).map (fun x => (!h.testBit x).toNat)).sum
def counts (a b : Mask) : Vector := fun d => pairCount (col d) a b
def total (v : Vector) := v 0 + v 1 + v 2 + v 3 + v 4 + v 5
def oddCols (v : Vector) := ∀ d < 6, v d % 2 = 1
def middle (v : Vector) := ∀ d < 6, 39 ≤ v d ∧ v d ≤ 43
def weak (q v : Vector) := ∀ d < 6, q d ≤ v d
def capacity (v : Vector) := ∀ d < 6, v d ≤ 44 ∧ total v ≤ v d + 208

private theorem reduceStep (v : Vector) (ho : oddCols v) (hm : middle v)
    (h : 246 < total v) :
    ∃ w, weak w v ∧ oddCols w ∧ middle w ∧ total w + 2 = total v := by
  have large : ∃ i, i < 6 ∧ 41 ≤ v i := by
    apply Classical.byContradiction
    intro hn
    have small (d : Nat) (hd : d < 6) : v d ≤ 40 := by
      by_cases p : 41 ≤ v d
      · exact False.elim (hn ⟨d,hd,p⟩)
      · omega
    have := small 0 (by decide)
    have := small 1 (by decide)
    have := small 2 (by decide)
    have := small 3 (by decide)
    have := small 4 (by decide)
    have := small 5 (by decide)
    unfold total at h
    omega
  obtain ⟨i, hi, big⟩ := large
  let w : Vector := fun d => if d=i then v d-2 else v d
  have point (d : Nat) (hd : d<6) : w d ≤ v d ∧ w d % 2=1 ∧ 39 ≤ w d ∧ w d ≤ 43 := by
    have := ho d hd
    have := hm d hd
    by_cases eq : d=i
    · subst d; simp only [w, ↓reduceIte]; omega
    · simp only [w,eq,↓reduceIte]; omega
  refine ⟨w, fun d hd => (point d hd).1, fun d hd => (point d hd).2.1,
    fun d hd => (point d hd).2.2, ?_⟩
  have opts : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 := by omega
  rcases opts with rfl|rfl|rfl|rfl|rfl|rfl <;> simp [total,w] <;> omega

theorem reduce (n : Nat) (v : Vector) (ho : oddCols v) (hm : middle v)
    (large : total v = 246 + 2*n) :
    ∃ q, weak q v ∧ oddCols q ∧ middle q ∧ total q=246 := by
  induction n generalizing v with
  | zero => exact ⟨v,fun _ _ => Nat.le_refl _,ho,hm,by omega⟩
  | succ n ih =>
    obtain ⟨w,hw,ow,mw,tw⟩ := reduceStep v ho hm (by omega)
    obtain ⟨q,hq,oq,mq,tq⟩ := ih w ow mw (by omega)
    exact ⟨q,fun d hd => Nat.le_trans (hq d hd) (hw d hd),oq,mq,tq⟩

theorem reduceLarge (v : Vector) (ho : oddCols v) (hc : capacity v) (large : 244 < total v) :
    ∃ q, weak q v ∧ oddCols q ∧ middle q ∧ total q=246 := by
  have ev : total v % 2 = 0 := by
    have := ho 0 (by decide)
    have := ho 1 (by decide)
    have := ho 2 (by decide)
    have := ho 3 (by decide)
    have := ho 4 (by decide)
    have := ho 5 (by decide)
    unfold total
    omega
  have medium : middle v := by
    intro d hd
    have := ho d hd
    have := hc d hd
    omega
  exact reduce ((total v - 246)/2) v ho medium (by omega)

/-- A chart maps each target horizontal slot back to its source. Active
    target slots must remain active in the source. This allows extra holes. -/
structure Chart (h : Nat) (q : Vector) (target : Nat) (goals : List Nat) where
  edge : Nat → Nat
  axis : Nat → Nat
  inRange : ∀ d < 6, axis d < 6
  axisCount : ∀ d < 6, ((col d).map edge).Perm (col (axis d))
  slots : ∀ e ∈ ids, edge e ∈ ids
  faceMap : ∀ f ∈ faces, ∃ f' ∈ faces, ∀ x ∈ f', x ∈ f.map edge
  activeMap : ∀ e ∈ ids, act target e=true → act h (edge e)=true
  goal : ∀ d < 6, goals[d]?.getD 0 ≤ q (axis d)

private theorem permSum {a b : List Nat} (p : a.Perm b) : a.sum = b.sum := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp only [List.sum_cons,ih]
  | swap => simp only [List.sum_cons]; omega
  | trans _ _ i j => exact i.trans j

theorem transport {h q t goals} (c : Chart h q t goals) (a b : Mask)
    (free : squareFree h a b) (w : weak q (counts a b)) :
    squareFree t (a ∘ c.edge) (b ∘ c.edge) ∧ goalsMet goals (a ∘ c.edge) (b ∘ c.edge) := by
  obtain ⟨fa,fb,conf⟩ := (physical ids faces ends a b h.testBit).mp free
  have hor (x : Mask) (fx : Free faces x) : Free faces (x ∘ c.edge) := by
    intro f hf
    obtain ⟨l,hl,sub⟩ := c.faceMap f hf
    obtain ⟨e,he,off⟩ := fx l hl
    obtain ⟨i,hi,p⟩ := List.mem_map.mp (sub e he)
    exact ⟨i,hi,(congrArg x p).trans off⟩
  constructor
  · apply (physical _ _ _ _ _ _).mpr
    exact ⟨hor a fa, hor b fb,
      fun e he ha => conf (c.edge e) (c.slots e he) (c.activeMap e he ha)⟩
  · intro d hd
    have cc := permSum ((c.axisCount d hd).map (fun e => (a e).toNat+(b e).toNat))
    have eq : pairCount (col d) (a ∘ c.edge) (b ∘ c.edge) = counts a b (c.axis d) := by
      simpa only [counts,pairCount,List.map_map,Function.comp_def] using cc
    rw [eq]
    exact Nat.le_trans (c.goal d hd) (w (c.axis d) (c.inRange d hd))

def PhysicalCover (bank : List Wired) : Prop :=
  ∀ (h : Nat) (a b : Mask) (q : Vector), 52 ≤ heavy h → squareFree h a b →
    weak q (counts a b) → oddCols q → middle q → total q = 246 →
    ∃ p ∈ bank, Nonempty (Chart h q p.board.holes p.board.goals)

def CapacityInput : Prop :=
  ∀ h a b, 52 ≤ heavy h → squareFree h a b → capacity (counts a b)

theorem bound (bank : List Wired) (cover : PhysicalCover bank) (caps : CapacityInput)
    (refuted : ∀p∈bank,∀a b,squareFree p.board.holes a b → ¬goalsMet p.board.goals a b)
    (h : Nat) (a b : Mask) (hh : 52 ≤ heavy h)
    (hf : squareFree h a b) (ho : oddCols (counts a b)) : total (counts a b) ≤ 244 := by
  by_cases bad : 244 < total (counts a b)
  · obtain ⟨q,w,oq,mq,tq⟩ := reduceLarge _ ho (caps h a b hh hf) bad
    obtain ⟨p,hp,⟨c⟩⟩ := cover h a b q hh hf w oq mq tq
    obtain ⟨f,g⟩ := transport c a b hf w
    exact False.elim (refuted p hp _ _ f g)
  · omega

#print axioms transport
#print axioms bound
end Odd72
