import WitnessData

namespace Q8Certificate

abbrev Vertex := Fin 256
abbrev Rows := Vertex → List Vertex

def unitStep (u v : Vertex) : Prop :=
  ∃ i : Nat, i < 8 ∧ (u.val ^^^ v.val) = 2 ^ i

def Adj (r : Rows) (u v : Vertex) : Prop := v ∈ r u

/-- The two inequalities distinguish opposite vertices. Neighbours are
different in a graph whose edges each change one bit. -/
def HasFourCycle (r : Rows) : Prop :=
  ∃ a b c d, a ≠ c ∧ b ≠ d ∧ Adj r a b ∧ Adj r b c ∧ Adj r c d ∧ Adj r d a

structure CubeSubgraph (r : Rows) : Prop where
  distinct : ∀ u, (r u).Nodup
  symmetric : ∀ u v, Adj r u v → Adj r v u
  singleBit : ∀ u v, Adj r u v → unitStep u v

/-- In a simple symmetric table each edge has a unique increasing orientation. -/
def edgeList (r : Rows) : List (Vertex × Vertex) :=
  (List.finRange 256).flatMap fun u =>
    ((r u).filter (fun v => decide (u < v))).map fun v => (u, v)

theorem mem_edgeList (r : Rows) (u v : Vertex) :
    (u, v) ∈ edgeList r ↔ u < v ∧ Adj r u v := by
  constructor
  · intro h
    obtain ⟨a, _, hm⟩ := List.mem_flatMap.mp h
    obtain ⟨b, hb, he⟩ := List.mem_map.mp hm
    cases he
    exact ⟨of_decide_eq_true (List.mem_filter.mp hb).2, (List.mem_filter.mp hb).1⟩
  · rintro ⟨hlt, hv⟩
    apply List.mem_flatMap.mpr
    refine ⟨u, ?_, List.mem_map.mpr ⟨v, List.mem_filter.mpr ⟨hv, decide_eq_true hlt⟩, rfl⟩⟩
    exact List.mem_ofFn.mpr ⟨u, rfl⟩

def AtLeast (k : Nat) : Prop :=
  ∃ r : Rows, CubeSubgraph r ∧ ¬ HasFourCycle r ∧ k ≤ (edgeList r).length

def Question683 : Prop := AtLeast 683

def rowCheck (r : Rows) (u : Vertex) : Bool :=
  decide (r u).Nodup &&
    (r u).all fun v =>
      decide (u ∈ r v) &&
        (((List.range 8).any fun i => decide ((u.val ^^^ v.val) = 2 ^ i)) &&
          (r v).all fun w =>
            decide (w = u) || (r w).all fun z =>
              decide (z = v) || decide (u ∉ r z))

theorem checker_sound (r : Rows) (h : ∀ u, rowCheck r u = true) :
    CubeSubgraph r ∧ ¬ HasFourCycle r := by
  have checks (u : Vertex) :
      (r u).Nodup ∧ ∀ v ∈ r u, u ∈ r v ∧
        (unitStep u v ∧ ∀ w ∈ r v, w = u ∨ ∀ z ∈ r w, z = v ∨ u ∉ r z) := by
    simpa only [rowCheck, unitStep, Bool.and_eq_true, Bool.or_eq_true,
      List.all_eq_true, List.any_eq_true, List.mem_range, decide_eq_true_eq] using h u
  refine ⟨⟨fun u => (checks u).1, ?_, ?_⟩, ?_⟩
  · exact fun u v huv => ((checks u).2 v huv).1
  · exact fun u v huv => ((checks u).2 v huv).2.1
  · rintro ⟨a,b,c,d,hac,hbd,hab,hbc,hcd,hda⟩
    have tail := ((checks a).2 b hab).2.2 c hbc
    exact ((tail.resolve_left (Ne.symm hac) d hcd).resolve_left (Ne.symm hbd)) hda

def witness (v : Vertex) : List Vertex := witnessTable[v.val]?.getD []

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verifiedRows : (List.finRange 256).all (rowCheck witness) = true := by
  decide +kernel

theorem witness_valid : CubeSubgraph witness ∧ ¬ HasFourCycle witness :=
  checker_sound witness fun u => List.all_eq_true.mp verifiedRows u
    (List.mem_ofFn.mpr ⟨u, rfl⟩)

set_option maxRecDepth 100000 in
theorem witness_size : (edgeList witness).length = 682 := by rfl

theorem atLeast682 : AtLeast 682 :=
  ⟨witness, witness_valid.1, witness_valid.2, Nat.le_of_eq witness_size.symm⟩

/-- Calibration: adding the missing edge {0,8} creates 0-1-9-8-0. -/
def plus08 (v : Vertex) : List Vertex :=
  if v = 0 then 8 :: witness v else if v = 8 then 0 :: witness v else witness v

set_option maxRecDepth 100000 in
theorem plus08_size : (edgeList plus08).length = 683 := by rfl

set_option maxRecDepth 100000 in
theorem plus08_hasCycle : HasFourCycle plus08 := by
  refine ⟨0, 1, 9, 8, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> first | decide | (unfold Adj; decide)

#print axioms atLeast682
#print axioms plus08_hasCycle
end Q8Certificate
