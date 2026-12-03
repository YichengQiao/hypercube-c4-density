import Columns73
namespace Joint73
open Charge72 Joint72
def legal37 (c : Constraints) (target : Nat) (x y z : Mask) :=
  compatible c.sites c.H x y z ∧ respects c.left x ∧ respects c.right y ∧ respects c.far z ∧
    target ≤ weight c.sites x + weight c.sites y ∧ 37 ≤ weight c.sites z

private theorem accepts (ok : respects r x) (no : avoids l x)
    (p : Partition s) (hp : valid r l p) : p.accepts x := by
  refine ⟨?_,fun a h => no a (hp.2 a h)⟩
  intro q h
  cases hx:x q.1
  · simp
  · simp [ok q.1 q.2 (hp.1 q h) hx]

private theorem bound (p : Partition s) (x : Mask) (h : p.accepts x) : weight s x ≤ p.bound := by
  have := charge s p x (fun _=>false) h (by simp [Partition.marks])
  omega

/-- The marks outside free sites must be exposable by an equally strong bound.
    No invocation of an optimal matching oracle is needed for soundness. -/
def seen (r : Rel) (l : List Nat) (t : Partition s) (m : Mask) (tight : Prop) :=
  ∀ a∈ends t.matching ++ t.banned,m a=true →
    tight ∧ ∃ p : Partition s, valid r l p ∧ p.bound ≤ t.bound ∧ a∈p.free

private theorem marks (x m : Mask) (t : Partition s)
    (ok : respects r x) (no : avoids l x) (w : seen r l t m T)
    (h : T → t.bound ≤ weight s x) : t.marks x m := by
  intro a mem e
  obtain ⟨f,p,v,le,ha⟩ := w a mem e
  exact exposed s p x (accepts ok no p v) (Nat.le_trans le (h f)) a ha

/-- A refutation uses matching bounds, charges on unmatched or forced sites,
    and branches on an unfillable square. -/
inductive Refutation (c : Constraints) (target : Nat) : List Nat → List Nat → List Nat → Prop
| leaf {a b d : List Nat} (p q u : Partition c.sites)
    (vp : valid c.left a p) (vq : valid c.right b q) (vu : valid c.far d u)
    (m n v : Mask)
    (wp : seen c.left a p m (p.bound+q.bound=target))
    (wq : seen c.right b q n (p.bound+q.bound=target))
    (wu : seen c.far d u v (u.bound=37))
    (loss : p.bound+q.bound < target ∨ u.bound < 37 ∨
      p.bound+q.bound+u.bound < target+37 + weight c.sites (inter c.H m n v)) :
    Refutation c target a b d
| pick {a b d : List Nat} (i : Nat) (site : i∈c.sites) (vert : c.H i=true)
    (x : Refutation c target (i::a) b d) (y : Refutation c target a (i::b) d)
    (z : Refutation c target a b (i::d)) : Refutation c target a b d

private theorem cons (h : avoids l x) (hi : x i=false) : avoids (i::l) x := by
  intro a m
  rcases List.mem_cons.mp m with eq|m
  · simpa [eq] using hi
  · exact h a m

theorem excludes (c : Constraints) (T : Nat) (a b d : List Nat)
    (r : Refutation c T a b d) (x y z : Mask) (hx : avoids a x) (hy : avoids b y)
    (hz : avoids d z) (ok : legal37 c T x y z) : False := by
  obtain ⟨v,px,py,pz,sz,fz⟩ := ok
  induction r with
  | leaf p q u vp vq vu m n w wp wq wu loss =>
    have sx := accepts px hx p vp
    have sy := accepts py hy q vq
    have su := accepts pz hz u vu
    have := bound p x sx
    have := bound q y sy
    have := bound u z su
    have lx := charge _ p x m sx (marks x m p px hx wp (by omega))
    have ly := charge _ q y n sy (marks y n q py hy wq (by omega))
    have lz := charge _ u z w su (marks z w u pz hz wu (by omega))
    have := conflict c.sites c.H x y z m n w v
    omega
  | pick i site vert _ _ _ ix iy iz =>
    have h := v i site
    cases qa:x i
    · exact ix (cons hx qa) hy hz
    cases qb:y i
    · exact iy hx (cons hy qb) hz
    have qc:z i=false := by simpa [inter,both,vert,qa,qb] using h
    exact iz hx hy (cons hz qc)

theorem impossible (r : Refutation c T [] [] []) (x y z : Mask) : ¬legal37 c T x y z :=
  excludes c T [] [] [] r x y z (by simp [avoids]) (by simp [avoids]) (by simp [avoids])


open Frame72 Full62 Light71 Boundary69
theorem physical (g : Graph) (sq : free g) (h i : Axis) (hi : h≠i) (s : Bool)
    (prof : Paper70.ProfileA g h) (hs : joins g i h s=51) :
    ¬Refutation (board g h i s) 85 [] [] [] := by
  have a:=sideTotal g h i hi s
  have b:=sideTotal g h i hi (!s)
  have c:=sumHoles g h i hi s
  have e:=prof.1
  have count : joins g i h (!s)=37:=by omega
  intro bad
  apply impossible bad (bit g i (move h false)) (bit g i (move h true))
    (bit g h (move i (!s)))
  refine ⟨square g sq h i hi s,independent g sq i h _,independent g sq i h _,
    independent g sq h i _,?_,?_⟩
  · simp only [board,across g h i hi,prof.2 i (Ne.symm hi),Nat.le_refl]
  · simp only [board,side g h i hi,count,Nat.le_refl]

#print axioms impossible
#print axioms physical
end Joint73
