import Problem76
namespace Meet76
open Core75 Fold75 Edge76 Problem76
set_option maxRecDepth 6000
set_option maxHeartbeats 750000

theorem nils (p : Instance) (u : p.cut x i) (v : p.cut x j) (ne : i ≠ j) :
    1 ≤ p.nils x i + p.nils x j := by
  have q := p.odd x (List.mem_range.mp u.1) i j ne u.2.1 v.2.1
  change even (shape p.E i j x) = false at q
  have s := Sites75.one axes Sites75.nodup j (Sites75.member j) (p.hole x i)
  have t := Sites75.one axes Sites75.nodup i (Sites75.member i) (p.hole x j)
  change p.hole x i j ≤ p.nils x i at s
  change p.hole x j i ≤ p.nils x j at t
  have r : p.hole x i j + p.hole x j i = 1 := by
    cases a : p.E (step x i) j <;> cases b : p.E (step x j) i <;>
      simp [Instance.hole, shape, even, a, b, ne, Ne.symm ne, u.2.1, v.2.1,
        u.2.2.2,v.2.2.2] at q ⊢
  omega

def blocks (p : Instance) (x : Nat) (i : Axis) (e : Key) :=
  ∃ d, p.overlap x i d ∧
    (e=slot x d ∨ e=slot (step x i) d ∨ e=slot (step x d) i)

private theorem shifted (x : Nat) (i j d b : Axis) (ne : i ≠ j)
    (h : d ≠ i) : slot (step x i) d ≠ slot (step x j) b := by
  intro eq
  rcases (points _ _ _ _ eq).2 with t | t
  · have q := congrArg (fun y : Nat => y.testBit i.val) t
    simp only [bit, Edge76.stay _ _ _ (Ne.symm ne)] at q
    cases a : x.testBit i.val <;> simp [a] at q
  · have q := congrArg (fun y : Nat => y.testBit i.val) t
    simp only [Edge76.stay _ _ _ h, bit, Edge76.stay _ _ _ (Ne.symm ne)] at q
    cases a : x.testBit i.val <;> simp [a] at q

theorem touches (p : Instance) (u : p.cut x i) (v : p.cut x j) (ne : i ≠ j)
    (first : blocks p x i e) (second : blocks p x j e) : e = slot x e.1 := by
  obtain ⟨d,h,r⟩ := first
  obtain ⟨b,k,s⟩ := second
  have dj : d ≠ j := by
    intro eq; subst d
    have a := h.2.2.1
    rw [v.2.2.2] at a
    contradiction
  have bi : b ≠ i := by
    intro eq; subst b
    have a := k.2.2.1
    rw [u.2.2.2] at a
    contradiction
  rcases r with r | r | r
  · subst e; rfl
  · rcases s with s | s | s
    · rw [s]; rfl
    · exact (shifted x i j d b ne h.1 (r.symm.trans s)).elim
    · exact (dj (congrArg Prod.fst (r.symm.trans s))).elim
  · rcases s with s | s | s
    · rw [s]; rfl
    · exact (bi (congrArg Prod.fst (s.symm.trans r))).elim
    · exact (ne (congrArg Prod.fst (r.symm.trans s))).elim

theorem incident (p : Instance) (u : p.cut x i) (v : p.cut x j) (ne : i ≠ j)
    (first : ∀ e, p.buy e → blocks p x i e)
    (second : ∀ e, p.buy e → blocks p x j e) :
    ∀ e, p.buy e → e = slot x e.1 :=
  fun e h => touches p u v ne (first e h) (second e h)

#print axioms nils
#print axioms incident
end Meet76
