import Std

namespace Payer89

private theorem erased {e : Nat} {t : List Nat} (he : e ∈ t) :
    (t.erase e).length + 1 = t.length := by
  induction t with
  | nil => simp at he
  | cons a t ih =>
    by_cases h : a = e
    · simp [h]
    · have k := ih ((List.mem_cons.mp he).resolve_left (Ne.symm h))
      simp [List.erase_cons, h, k]

abbrev Mask := Nat → Prop
abbrev Pays := Nat → Nat → Prop

def Covers (W : Mask) (R : Pays) (S : List Nat) : Prop :=
  ∀ f, W f → ∃ e ∈ S, R e f

def Private (W : Mask) (R : Pays) (S : List Nat) : Prop :=
  ∀ e ∈ S, ∃ f, W f ∧ R e f ∧ ∀ b ∈ S, R b f → b = e

theorem private_prefix {W R S P} (p : Private W R P) (s : S ⊆ P) :
    Private W R S := by
  intro e he
  obtain ⟨f, hf, a, b⟩ := p e (s he)
  exact ⟨f, hf, a, fun z hz => b z (s hz)⟩

theorem minimal {W R} (M : List Nat) (h : Covers W R M) :
    ∃ P : List Nat, P ⊆ M ∧ P.length ≤ M.length ∧ Covers W R P ∧ Private W R P := by
  classical
  by_cases hp : Private W R M
  · exact ⟨M, fun _ he => he, Nat.le_refl _, h, hp⟩
  · have bad : ∃ e ∈ M, ∀ f, W f → R e f → ∃ b ∈ M, R b f ∧ b ≠ e := by
      apply Classical.byContradiction
      intro no
      apply hp
      intro e he
      apply Classical.byContradiction
      intro np
      apply no
      refine ⟨e,he,?_⟩
      intro f wf re
      apply Classical.byContradiction
      intro nh
      apply np
      refine ⟨f,wf,re,?_⟩
      intro b hb rb
      apply Classical.byContradiction
      intro eq
      exact nh ⟨b,hb,rb,eq⟩
    obtain ⟨e, he, hh⟩ := bad
    have hl : (M.erase e).length < M.length := by
      have a := erased he
      omega
    have hh' : Covers W R (M.erase e) := by
      intro f hf
      obtain ⟨t, ht, r⟩ := h f hf
      by_cases q : t = e
      · obtain ⟨b,hb,br,ne⟩ := hh f hf (q ▸ r)
        exact ⟨b, (List.mem_erase_of_ne ne).mpr hb, br⟩
      · exact ⟨t, (List.mem_erase_of_ne q).mpr ht, r⟩
    obtain ⟨P,ps,pl,pc,pp⟩ := minimal (M.erase e) hh'
    exact ⟨P,fun _ h => List.mem_of_mem_erase (ps h), by omega, pc, pp⟩
termination_by M.length

def Missing (W : Mask) (R : Pays) (S : List Nat) (f : Nat) : Prop :=
    W f ∧ ∀ e ∈ S, ¬ R e f

def ValidChoice (W : Mask) (R : Pays) (next : List Nat → Nat) : Prop :=
    ∀ s, ¬ Covers W R s → Missing W R s (next s)

inductive Walk (W : Mask) (R : Pays) (next : List Nat → Nat) :
    List Nat → List Nat → Prop where
  | done {s} : Covers W R s → Private W R s → Walk W R next s s
  | more {s p e} : Private W R s → Missing W R s (next s) → R e (next s) →
      Walk W R next (e :: s) p → Walk W R next s p

theorem reach {W R next} (c : ValidChoice W R next) (P : List Nat)
    (hp : Covers W R P) (pp : Private W R P) (s t : List Nat)
    (ps : s ⊆ P) (pt : ∀ e ∈ P, e ∈ s ∨ e ∈ t) :
    ∃ b, Walk W R next s b ∧ b ⊆ P ∧ P ⊆ b ∧ b.length ≤ s.length + t.length := by
  classical
  by_cases h : Covers W R s
  · have inc : P ⊆ s := by
      intro e he
      obtain ⟨f,hf,_,unique⟩ := pp e he
      obtain ⟨a,ha,ar⟩ := h f hf
      exact (unique a (ps ha) ar) ▸ ha
    exact ⟨s,.done h (private_prefix pp ps),ps,inc,by omega⟩
  · have k := c s h
    obtain ⟨e,he,er⟩ := hp (next s) k.1
    have et : e ∈ t := (pt e he).resolve_left (fun es => k.2 e es er)
    have len := erased et
    have sub : e :: s ⊆ P := by
      intro a ha
      rcases List.mem_cons.mp ha with rfl|ha
      · exact he
      · exact ps ha
    have nt : ∀ a ∈ P, a ∈ e :: s ∨ a ∈ t.erase e := by
      intro a ha
      by_cases eq : a = e
      · simp [eq]
      rcases pt a ha with hs|ht
      · simp [hs]
      · exact .inr ((List.mem_erase_of_ne eq).mpr ht)
    obtain ⟨b,walk,bs,pb,bl⟩ := reach c P hp pp (e :: s) (t.erase e) sub nt
    simp only [List.length_cons] at bl
    exact ⟨b,.more (private_prefix pp ps) k er walk,bs,pb,by omega⟩
termination_by t.length
decreasing_by omega

theorem seed {W R next} (c : ValidChoice W R next) (M : List Nat)
    (h : Covers W R M) : ∃ b, Walk W R next [] b ∧ b ⊆ M ∧ b.length ≤ M.length := by
  obtain ⟨P,pm,pl,pc,pp⟩ := minimal M h
  obtain ⟨b,walk,bp,_,bl⟩ := reach c P pc pp [] P (by simp) (by simp)
  exact ⟨b,walk,fun _ hb => pm (bp hb),by simp at bl; omega⟩

private theorem count_bound (u v : Nat → Bool) (xs : List Nat)
    (h : ∀ a ∈ xs, ¬(u a = true ∧ v a = true)) :
    (xs.filter u).length + (xs.filter v).length ≤ xs.length := by
  induction xs with
  | nil => simp
  | cons b xs ih =>
    have both := h b (by simp)
    have t := ih (fun a ha => h a (by simp [ha]))
    cases p : u b <;> cases q : v b <;> simp [p,q] at both ⊢ <;> omega

/-- Strict restore inequalities force an unmarked bridge between two deletion groups. -/
theorem crossing (A S T : List Nat) (U V : Nat → Bool) (marked : Mask) (cofacial : Pays)
    (count : A.length = S.length + T.length + 1)
    (restoreS : S.length < (A.filter U).length)
    (restoreT : T.length < (A.filter V).length)
    (left : ∀ a ∈ A, U a = true → ∃ d ∈ S, cofacial d a)
    (right : ∀ a ∈ A, V a = true → ¬marked a ∧ ∃ d ∈ T, cofacial d a) :
    ∃ a ∈ A, ¬marked a ∧ (∃ d ∈ S, cofacial d a) ∧ ∃ d ∈ T, cofacial d a := by
  classical
  apply Classical.byContradiction
  intro bad
  have h := count_bound U V A (by
    intro a ha b
    obtain ⟨n,k⟩ := right a ha b.2
    exact bad ⟨a,ha,n,left a ha b.1,k⟩)
  omega

/-- A non-blocker hit, two additions, or an addition opposite the only
    source edge consumes one unit on this square. These tests use OR. -/
theorem square_cost (h a m o n : Nat)
    (odd : h = 1 ∨ h = 3) (hd : m ≤ h)
    (hu : h + a ≤ 4) (hg : h - m + a < 4)
    (nh : n ≠ 0 → h = 1 ∧ 1 ≤ a ∧ (a = 1 → 1 ≤ o)) :
    (if h+a = 4 then 1 else 0) +
    (if 2 ≤ a ∨ (h = 1 ∧ 1 ≤ a ∧ 1 ≤ m) ∨ n ≠ 0 then 1 else 0) ≤
      (a+m)/2 + o := by
  split <;> split <;> omega

/-- At four arms of a chosen heavy deletion, s counts triples and l,r
    count distinct singleton additions at its two ends. -/
theorem motifs (s l r : Nat) (lr : r ≤ l) (total : l+r+s ≤ 4)
    (cap : s + (l+s)*(l+s-1)/2 + (r+s)*(r+s-1)/2 ≤ 2) :
    (s = 0 ∧ l ≤ 2) ∨ (s = 1 ∧ l ≤ 1 ∧ r = 0) := by
  have hs : s = 0 ∨ s = 1 ∨ s = 2 := by omega
  have hl : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 ∨ l = 4 := by omega
  have hr : r = 0 ∨ r = 1 ∨ r = 2 := by omega
  rcases hs with rfl|rfl|rfl <;> rcases hl with rfl|rfl|rfl|rfl|rfl <;>
    rcases hr with rfl|rfl|rfl <;> omega

#print axioms square_cost
#print axioms motifs
#print axioms crossing
#print axioms seed
end Payer89
