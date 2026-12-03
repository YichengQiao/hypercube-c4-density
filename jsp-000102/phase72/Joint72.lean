import Charge72
namespace Joint72
open Charge72

abbrev Rel := Nat → Nat → Prop
structure Constraints where
  sites : List Nat
  H : Mask
  left : Rel
  right : Rel
  far : Rel

def respects (r : Rel) (x : Mask) := ∀ a b, r a b → x a=true → x b=false
def legal (c : Constraints) (target : Nat) (x y z : Mask) :=
  compatible c.sites c.H x y z ∧ respects c.left x ∧ respects c.right y ∧ respects c.far z ∧
    target ≤ weight c.sites x + weight c.sites y ∧ 36 ≤ weight c.sites z

def avoids (l : List Nat) (x : Mask) := ∀ a ∈ l, x a=false
def valid (r : Rel) (l : List Nat) (t : Partition s) :=
  (∀ p∈t.matching, r p.1 p.2) ∧ (∀ a ∈ t.banned,a∈l)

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
def witnessed (r : Rel) (l : List Nat) (t : Partition s) (m : Mask) (tight : Prop) :=
  ∀ a∈ends t.matching ++ t.banned,m a=true →
    tight ∧ ∃ p : Partition s, valid r l p ∧ p.bound ≤ t.bound ∧ a∈p.free

private theorem marks (x m : Mask) (t : Partition s)
    (ok : respects r x) (no : avoids l x) (w : witnessed r l t m T)
    (h : T → t.bound ≤ weight s x) : t.marks x m := by
  intro a mem e
  obtain ⟨f,p,v,le,ha⟩ := w a mem e
  exact exposed s p x (accepts ok no p v) (Nat.le_trans le (h f)) a ha

/-- A refutation uses matching bounds, charges on unmatched or forced sites,
    and branches on an unfillable square. -/
inductive Closed (c : Constraints) (target : Nat) : List Nat → List Nat → List Nat → Prop
| leaf {a b d : List Nat} (p q u : Partition c.sites)
    (vp : valid c.left a p) (vq : valid c.right b q) (vu : valid c.far d u)
    (m n v : Mask)
    (wp : witnessed c.left a p m (p.bound+q.bound=target))
    (wq : witnessed c.right b q n (p.bound+q.bound=target))
    (wu : witnessed c.far d u v (u.bound=36))
    (loss : p.bound+q.bound < target ∨ u.bound < 36 ∨
      p.bound+q.bound+u.bound < target+36 + weight c.sites (inter c.H m n v)) :
    Closed c target a b d
| pick {a b d : List Nat} (i : Nat) (site : i∈c.sites) (vert : c.H i=true)
    (x : Closed c target (i::a) b d) (y : Closed c target a (i::b) d)
    (z : Closed c target a b (i::d)) : Closed c target a b d

private theorem cons (h : avoids l x) (hi : x i=false) : avoids (i::l) x := by
  intro a m
  rcases List.mem_cons.mp m with eq|m
  · simpa [eq] using hi
  · exact h a m

theorem excludes (c : Constraints) (T : Nat) (a b d : List Nat)
    (r : Closed c T a b d) (x y z : Mask) (hx : avoids a x) (hy : avoids b y)
    (hz : avoids d z) (ok : legal c T x y z) : False := by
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

theorem impossible (r : Closed c T [] [] []) (x y z : Mask) : ¬legal c T x y z :=
  excludes c T [] [] [] r x y z (by simp [avoids]) (by simp [avoids]) (by simp [avoids])

def disable (x : Mask) (a : Nat) : Mask := fun i=>if a=i then false else x i

private theorem unchanged (s : List Nat) (h : a∉s) (x : Mask) :
    weight s (disable x a)=weight s x := by
  unfold weight
  apply congrArg List.sum
  apply List.map_congr_left
  intro b m
  have ne : a≠b := fun e => h (e ▸ m)
  simp [disable,ne]
theorem one (s : List Nat) (nd : s.Nodup) (a : Nat) (x : Mask) :
    weight s x ≤ weight s (disable x a)+1 := by
  induction s with
  | nil => simp [weight]
  | cons b l ih =>
    have hp:=List.nodup_cons.mp nd
    have smaller:=ih hp.2
    change (x b).toNat + weight l x ≤ (disable x a b).toNat+weight l (disable x a)+1
    by_cases eq:a=b
    · subst b
      rw [unchanged l hp.1 x]
      cases x a <;> simp [disable] <;> omega
    · have : disable x a b = x b := by simp [disable,eq]
      rw [this];omega

def strengthen (r : Rel) (a : Nat) (s : Rel) := ∀ i j,s i j → r i j ∨ a=i ∨ a=j
private theorem disabled (x : Mask) (a : Nat) (ok : respects r x)
    (h : strengthen r a s) : respects s (disable x a) := by
  intro i j e sel
  by_cases p:a=i
  · simp [disable,p] at sel
  by_cases q:a=j
  · simp [disable,q]
  simp only [disable,p,q,↓reduceIte] at sel ⊢
  rcases h i j e with w|w|w
  · exact ok i j w sel
  · exact (p w).elim
  · exact (q w).elim

theorem parentLeft (c : Constraints) (nd : c.sites.Nodup) (a : Nat)
    (r : Rel) (he : strengthen c.left a r) (x y z : Mask) (h : legal c T x y z) :
    legal {c with left:=r} (T-1) (disable x a) y z := by
  obtain ⟨v,p,q,u,m,n⟩:=h
  have miss:=one c.sites nd a x
  have bound:T-1 ≤ weight c.sites (disable x a) + weight c.sites y := by omega
  refine ⟨?_,disabled x a p he,q,u,bound,n⟩
  intro j hj
  by_cases e:a=j
  · simp [inter,both,disable,e]
  · simpa [inter,both,disable,e] using v j hj

theorem parentRight (c : Constraints) (nd : c.sites.Nodup) (a : Nat)
    (r : Rel) (he : strengthen c.right a r) (x y z : Mask) (h : legal c T x y z) :
    legal {c with right:=r} (T-1) x (disable y a) z := by
  obtain ⟨v,p,q,u,m,n⟩:=h
  have miss:=one c.sites nd a y
  have bound:T-1 ≤ weight c.sites x + weight c.sites (disable y a) := by omega
  refine ⟨?_,p,disabled y a q he,u,bound,n⟩
  intro j hj
  by_cases e:a=j
  · simp [inter,both,disable,e]
  · simpa [inter,both,disable,e] using v j hj

#print axioms impossible
#print axioms parentLeft
#print axioms parentRight
end Joint72
