import CubeGeometry
import Certificate

namespace BitBridge
open CubeGeometry

/-- Coordinate zero is the least significant bit of the integer vertex label. -/
def decode (u : Fin 256) : Vertex := fun i => u.val.testBit i.val

private def pack : (n : Nat) → (Fin n → Bool) → Nat
  | 0, _ => 0
  | n + 1, f => 2 * pack n (fun t => f t.succ) + (f 0).toNat

private theorem pack_lt (n : Nat) (f : Fin n → Bool) : pack n f < 2 ^ n := by
  induction n with
  | zero => simp [pack]
  | succ n ih =>
    have h := ih (fun t => f t.succ)
    rw [pack, Nat.pow_succ]
    cases e : f 0 <;> simp [e, Bool.toNat] <;> omega

private theorem pack_bit (n : Nat) (f : Fin n → Bool) (i : Fin n) :
    (pack n f).testBit i.val = f i := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [Fin.val_zero, pack, Nat.testBit_zero]
      cases h : f 0 <;> simp [h, Bool.toNat]
    · rw [pack, Fin.val_succ, Nat.testBit_succ]
      have div2 : (2 * pack n (fun t => f t.succ) + (f 0).toNat) / 2 =
          pack n (fun t => f t.succ) := by
        cases h : f 0 <;> simp [h, Bool.toNat] <;> omega
      rw [div2]
      exact ih (fun t => f t.succ) j

def encode (v : Vertex) : Fin 256 := ⟨pack 8 v, pack_lt 8 v⟩

@[simp] theorem decode_encode (v : Vertex) : decode (encode v) = v := by
  funext i
  exact pack_bit 8 v i

@[simp] theorem encode_decode (u : Fin 256) : encode (decode u) = u := by
  have eq : BitVec.ofFin (w := 8) (encode (decode u)) = BitVec.ofFin u := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    exact congrFun (decode_encode (decode u)) ⟨i, hi⟩
  exact congrArg BitVec.toFin eq

theorem xor_eq_iff_flip (u v : Fin 256) (i : Direction) :
    u.val ^^^ v.val = 2 ^ i.val ↔ decode v = flip (decode u) i := by
  constructor
  · intro eq
    funext j
    have bit := congrArg (fun n : Nat => n.testBit j.val) eq
    change (u.val ^^^ v.val).testBit j.val = (2 ^ i.val).testBit j.val at bit
    rw [Nat.testBit_xor, Nat.testBit_two_pow] at bit
    by_cases h : j = i
    · subst j
      simp [CubeGeometry.flip, decode]
      cases hu : u.val.testBit i.val <;> cases hv : v.val.testBit i.val <;>
        simp_all
    · have hne : i.val ≠ j.val := fun e => h (Fin.ext e.symm)
      simp [CubeGeometry.flip, decode, h]
      cases hu : u.val.testBit j.val <;> cases hv : v.val.testBit j.val <;>
        simp_all
  · intro eq
    apply Nat.eq_of_testBit_eq
    intro k
    rw [Nat.testBit_xor, Nat.testBit_two_pow]
    by_cases hk : k < 8
    · let j : Direction := ⟨k, hk⟩
      have bit : v.val.testBit k = (if j = i then !(u.val.testBit k) else u.val.testBit k) :=
        congrFun eq j
      by_cases h : j = i
      · have hv : i.val = k := (congrArg Fin.val h).symm
        simp [hv, h] at bit ⊢
        cases hu : u.val.testBit k <;> simp_all
      · have hv : i.val ≠ k := fun e => h (Fin.ext e.symm)
        simp [hv, h] at bit ⊢
        cases hu : u.val.testBit k <;> simp_all
    · have hp : 256 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide : 0 < 2) (show 8 ≤ k by omega)
      have hne : i.val ≠ k := by omega
      rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le u.isLt hp)]
      rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le v.isLt hp)]
      simp [hne]

theorem unitStep_iff_adjacent (u v : Fin 256) :
    Q8Certificate.unitStep u v ↔ Adjacent (decode u) (decode v) := by
  constructor
  · rintro ⟨i, hi, h⟩
    exact ⟨⟨i, hi⟩, (xor_eq_iff_flip u v ⟨i, hi⟩).mp h⟩
  · rintro ⟨i, h⟩
    exact ⟨i.val, i.isLt, (xor_eq_iff_flip u v i).mpr h⟩

def liftRows (r : Q8Certificate.Rows) : EdgeRelation :=
  fun a b => Q8Certificate.Adj r (encode a) (encode b)

def liftEdgeList (r : Q8Certificate.Rows) : List (Vertex × Vertex) :=
  (Q8Certificate.edgeList r).map fun (u,v) => (decode u, decode v)

theorem mem_liftEdgeList (r : Q8Certificate.Rows) (a b : Vertex) :
    (a,b) ∈ liftEdgeList r ↔ encode a < encode b ∧ liftRows r a b := by
  constructor
  · intro edge
    obtain ⟨⟨u,v⟩, mem, eq⟩ := List.mem_map.mp edge
    change (decode u, decode v) = (a,b) at eq
    cases eq
    simpa only [encode_decode, liftRows] using (Q8Certificate.mem_edgeList r u v).mp mem
  · intro edge
    apply List.mem_map.mpr
    exact ⟨(encode a, encode b), (Q8Certificate.mem_edgeList r _ _).mpr edge,
           by simp only [decode_encode]⟩

theorem lift_undirected {r : Q8Certificate.Rows} (g : Q8Certificate.CubeSubgraph r) :
    Undirected (liftRows r) := fun a b h => g.symmetric (encode a) (encode b) h

theorem lift_subcube {r : Q8Certificate.Rows} (g : Q8Certificate.CubeSubgraph r) :
    SubcubeEdges (liftRows r) := by
  intro a b h
  simpa only [decode_encode] using
    (unitStep_iff_adjacent _ _).mp (g.singleBit (encode a) (encode b) h)

theorem lift_cycle_iff (r : Q8Certificate.Rows) :
    HasC4 (liftRows r) ↔ Q8Certificate.HasFourCycle r := by
  constructor
  · rintro ⟨a,b,c,d,ac,bd,ab,bc,cd,da⟩
    refine ⟨encode a, encode b, encode c, encode d, ?_, ?_, ab, bc, cd, da⟩
    · intro e
      exact ac (by simpa using congrArg decode e)
    · intro e
      exact bd (by simpa using congrArg decode e)
  · rintro ⟨a,b,c,d,ac,bd,ab,bc,cd,da⟩
    refine ⟨decode a, decode b, decode c, decode d, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro e
      exact ac (by simpa using congrArg encode e)
    · intro e
      exact bd (by simpa using congrArg encode e)
    · simpa only [liftRows, encode_decode] using ab
    · simpa only [liftRows, encode_decode] using bc
    · simpa only [liftRows, encode_decode] using cd
    · simpa only [liftRows, encode_decode] using da

theorem witness_noC4 : ¬ HasC4 (liftRows Q8Certificate.witness) :=
  fun cycle => Q8Certificate.witness_valid.2 ((lift_cycle_iff _).mp cycle)

theorem witness_edges : (liftEdgeList Q8Certificate.witness).length = 682 := by
  simpa only [liftEdgeList, List.length_map] using Q8Certificate.witness_size

theorem witness_all_faces (v : Vertex) (i j : Direction)
    (hij : i.val < j.val) (hi : v i = false) (hj : v j = false) :
    ¬ SquareAt (liftRows Q8Certificate.witness) v i j :=
  (noC4_iff_all_faces (lift_subcube Q8Certificate.witness_valid.1)
    (lift_undirected Q8Certificate.witness_valid.1)).mp witness_noC4 v i j hij hi hj

/-- The per-face constraint is the negation of its four boundary edges all
being selected. A canonical face is indexed by the two increasing direction
indices and the corner where both those bits are zero. -/
def AllFaceClauses (r : Q8Certificate.Rows) : Prop :=
  ∀ (v : Vertex) (i j : Direction), i.val < j.val → v i = false → v j = false →
    ¬ SquareAt (liftRows r) v i j

abbrev FaceIndex := Fin 256 × (Direction × Direction)

def faceIndices : List FaceIndex :=
  (List.finRange 256).flatMap fun v =>
    (List.finRange 8).flatMap fun i =>
      ((List.finRange 8).filter fun j =>
        decide (i.val < j.val ∧ decode v i = false ∧ decode v j = false)).map
        fun j => (v,i,j)

theorem mem_faceIndices (v : Fin 256) (i j : Direction) :
    (v,i,j) ∈ faceIndices ↔ i.val < j.val ∧ decode v i = false ∧ decode v j = false := by
  have range_mem {n : Nat} (u : Fin n) : u ∈ List.finRange n := List.mem_ofFn.mpr ⟨u, rfl⟩
  simp [faceIndices, range_mem]
  constructor
  · rintro ⟨_, _, _, h, rfl, rfl, rfl⟩
    exact h
  · intro h
    exact ⟨v,i,j,h,rfl,rfl,rfl⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem face_count : faceIndices.length = 1792 := by rfl

theorem all_clauses_iff_list (r : Q8Certificate.Rows) :
    AllFaceClauses r ↔ ∀ f ∈ faceIndices, ¬ SquareAt (liftRows r) (decode f.1) f.2.1 f.2.2 := by
  constructor
  · rintro all ⟨v,i,j⟩ mem
    obtain ⟨hij, hi, hj⟩ := (mem_faceIndices v i j).mp mem
    exact all (decode v) i j hij hi hj
  · intro all v i j hij hi hj
    have mem : (encode v, i, j) ∈ faceIndices := by
      apply (mem_faceIndices _ _ _).mpr
      simpa only [decode_encode] using And.intro hij (And.intro hi hj)
    simpa only [decode_encode] using all (encode v, i, j) mem

theorem graph_iff_all_clauses {r : Q8Certificate.Rows} (g : Q8Certificate.CubeSubgraph r) :
    (¬ Q8Certificate.HasFourCycle r) ↔ AllFaceClauses r := by
  rw [← lift_cycle_iff r]
  exact noC4_iff_all_faces (lift_subcube g) (lift_undirected g)

theorem question683_iff :
    Q8Certificate.Question683 ↔
      ∃ r : Q8Certificate.Rows, Q8Certificate.CubeSubgraph r ∧
        683 ≤ (Q8Certificate.edgeList r).length ∧ AllFaceClauses r := by
  constructor
  · rintro ⟨r, g, noCycle, size⟩
    exact ⟨r, g, size, (graph_iff_all_clauses g).mp noCycle⟩
  · rintro ⟨r, g, size, clauses⟩
    exact ⟨r, g, (graph_iff_all_clauses g).mpr clauses, size⟩

end BitBridge
