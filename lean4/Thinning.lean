import Certificate

namespace Q8Certificate

private theorem finRange_distinct (n : Nat) : (List.finRange n).Nodup := by
  induction n with
  | zero => simp [List.finRange_zero, List.Nodup]
  | succ n ih =>
    rw [List.finRange_succ, List.nodup_cons]
    refine ⟨?_, List.pairwise_map.mpr (List.Pairwise.imp (fun h eq => h (Fin.succ_inj.mp eq)) ih)⟩
    intro h
    obtain ⟨v, _, hv⟩ := List.mem_map.mp h
    exact Fin.succ_ne_zero v hv

/-- The edge list of every accepted graph counts each undirected edge once. -/
theorem edgeList_distinct (r : Rows) (g : CubeSubgraph r) : (edgeList r).Nodup := by
  apply List.pairwise_flatMap.mpr
  constructor
  · intro u _
    apply List.pairwise_map.mpr
    exact List.Pairwise.imp (fun h eq => h (congrArg Prod.snd eq))
      (List.Pairwise.sublist List.filter_sublist (g.distinct u))
  · apply List.Pairwise.imp (l := List.finRange 256) _ (finRange_distinct 256)
    intro a b hab x hx y hy hxy
    obtain ⟨u, _, rfl⟩ := List.mem_map.mp hx
    obtain ⟨v, _, rfl⟩ := List.mem_map.mp hy
    exact hab (congrArg Prod.fst hxy)

private def key (u v : Vertex) := if u < v then (u,v) else (v,u)

private theorem key_comm (u v : Vertex) : key u v = key v u := by
  have cmp : u.val < v.val ∨ u.val = v.val ∨ v.val < u.val := by omega
  rcases cmp with h|h|h
  · have h₁ : u < v := h
    have h₂ : ¬ v < u := by change ¬ v.val < u.val; omega
    simp [key, h₁, h₂]
  · have heq : u = v := Fin.ext h
    cases heq; rfl
  · have h₁ : v < u := h
    have h₂ : ¬ u < v := by change ¬ u.val < v.val; omega
    simp [key, h₁, h₂]

def keep (r : Rows) (es : List (Vertex × Vertex)) : Rows :=
  fun u => (r u).filter (fun v => decide (key u v ∈ es))

private theorem keep_adj (r : Rows) (es) (u v : Vertex) :
    Adj (keep r es) u v ↔ Adj r u v ∧ key u v ∈ es := by simp [Adj, keep]

private theorem keep_valid (r : Rows) (g : CubeSubgraph r) (es) :
    CubeSubgraph (keep r es) := by
  constructor
  · intro u; exact List.Pairwise.sublist List.filter_sublist (g.distinct u)
  · intro u v h
    obtain ⟨hv,hp⟩ := (keep_adj r es u v).mp h
    exact (keep_adj r es v u).mpr ⟨g.symmetric u v hv, key_comm u v ▸ hp⟩
  · intro u v h
    exact g.singleBit u v ((keep_adj r es u v).mp h).1

private theorem keep_free (r : Rows) (h : ¬ HasFourCycle r) (es) :
    ¬ HasFourCycle (keep r es) := by
  rintro ⟨a,b,c,d,hac,hbd,hab,hbc,hcd,hda⟩
  exact h ⟨a,b,c,d,hac,hbd, ((keep_adj ..).mp hab).1, ((keep_adj ..).mp hbc).1,
    ((keep_adj ..).mp hcd).1, ((keep_adj ..).mp hda).1⟩

private theorem edgeList_keep (r : Rows) (es) :
    edgeList (keep r es) = (edgeList r).filter (fun e => decide (e ∈ es)) := by
  unfold edgeList
  rw [List.filter_flatMap]
  apply congrArg (fun f => (List.finRange 256).flatMap f)
  funext u
  rw [List.filter_map]
  apply congrArg (List.map (fun v => (u, v)))
  simp only [keep, List.filter_filter, Function.comp_def]
  apply List.filter_congr
  intro v _
  by_cases h : u < v <;> simp [h, key]

private theorem filter_take {α : Type} [BEq α] [LawfulBEq α] (xs : List α)
    (hd : xs.Nodup) (k : Nat) :
    xs.filter (fun x => decide (x ∈ xs.take k)) = xs.take k := by
  let l := xs.take k
  let t := xs.drop k
  have hlt : l ++ t = xs := List.take_append_drop k xs
  have hp : (l ++ t).Nodup := hlt ▸ hd
  have disj := (List.pairwise_append.mp hp).2.2
  change xs.filter (fun x => decide (x ∈ l)) = l
  rw [← hlt, List.filter_append]
  have h₁ : l.filter (fun x => decide (x ∈ l)) = l :=
    List.filter_eq_self.mpr fun _ hx => decide_eq_true hx
  have h₂ : t.filter (fun x => decide (x ∈ l)) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro x ht hx
    exact disj x (of_decide_eq_true hx) x ht rfl
  rw [h₁,h₂,List.append_nil]

def Exactly (k : Nat) : Prop :=
  ∃ r : Rows, CubeSubgraph r ∧ ¬ HasFourCycle r ∧ (edgeList r).length = k

/-- Delete all but the first k edges in canonical orientation. -/
theorem atLeast_iff_exactly (k : Nat) : AtLeast k ↔ Exactly k := by
  constructor
  · rintro ⟨r,g,h,hk⟩
    let es := (edgeList r).take k
    refine ⟨keep r es, keep_valid r g es, keep_free r h es, ?_⟩
    dsimp only [es]
    rw [edgeList_keep]
    calc
      _ = ((edgeList r).take k).length :=
        congrArg List.length (filter_take (edgeList r) (edgeList_distinct r g) k)
      _ = k := List.length_take.trans (Nat.min_eq_left hk)
  · rintro ⟨r,g,h,hk⟩
    exact ⟨r,g,h,Nat.le_of_eq hk.symm⟩

theorem question683_iff_exactly : Question683 ↔ Exactly 683 := atLeast_iff_exactly 683

#print axioms question683_iff_exactly
end Q8Certificate
