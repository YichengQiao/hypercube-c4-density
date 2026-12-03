import Frame72

namespace Paper72
open Charge72 Joint72 Frame72 Light71 Full62
set_option maxRecDepth 14000
set_option maxHeartbeats 2000000

def exposedSet (t : Partition l) (W : Mask) :=
  ∀ i, W i=true → i∉ends t.matching ++ t.banned

/-- Pairwise disjoint charges on the X, Y and Z rows.
    Entries of W supply additional triples with no charged endpoint. -/
def packing (c : Constraints) (T : Nat) :=
  ∃ p q u : Partition c.sites, valid c.left [] p ∧ valid c.right [] q ∧ valid c.far [] u ∧
    ∃ W : Mask, exposedSet p W ∧ exposedSet q W ∧ exposedSet u W ∧
      (p.bound+q.bound < T ∨ u.bound < 36 ∨
        p.bound+q.bound+u.bound < T+36+weight c.sites (both c.H W))

theorem pack (c : Constraints) (T : Nat) (h : packing c T) : Closed c T [] [] [] := by
  obtain ⟨p,q,u,a,b,d,W,x,y,z,n⟩:=h
  have same : inter c.H W W W=both c.H W := by
    funext i
    unfold inter both
    cases W i <;> simp
  apply Closed.leaf p q u a b d W W W
  · intro i hit mark; exact (x i mark hit).elim
  · intro i hit mark; exact (y i mark hit).elim
  · intro i hit mark; exact (z i mark hit).elim
  · rwa [same]

/-- A strengthening of at most k ordinary bonds, followed by a packing. -/
inductive Reduction : Constraints → Nat → Nat → Prop
| done {c T k} (bad : packing c T) : Reduction c T k
| left {c T k} (a : Nat) (r : Rel) (h : strengthen c.left a r)
    (tail : Reduction {c with left:=r} (T-1) k) : Reduction c T (k+1)
| right {c T k} (a : Nat) (r : Rel) (h : strengthen c.right a r)
    (tail : Reduction {c with right:=r} (T-1) k) : Reduction c T (k+1)

theorem noExpansion (e : Reduction c T k) (nd : c.sites.Nodup)
    (x y z : Mask) (ok : legal c T x y z) : False := by
  induction e generalizing x y z with
  | done bad => exact impossible (pack _ _ bad) x y z ok
  | left i r h _ ih =>
    exact ih nd (disable x i) y z (parentLeft _ nd i r h x y z ok)
  | right i r h _ ih =>
    exact ih nd x (disable y i) z (parentRight _ nd i r h x y z ok)

def augmentable (g : Graph) (h i : Axis) (s : Bool) :=
  ∃ a < 256, ∃ d : Axis, d≠i ∧ d≠h ∧ a.testBit i.val=s ∧ on g a d=false ∧
    partialFree (fun k => if k=addr a d then true else g k) h i s

/-- These statements concern data without legal join sets. Their proofs
    by exhaustive geometry and matching are external to Lean. -/
structure Coverage : Prop where
  full : ∀ g h i s, horizontalData g h i s → interior g h i s=248 →
    Reduction (board g h i s) 85 0
  one : ∀ g h i s, horizontalData g h i s → interior g h i s=247 →
    Reduction (board g h i s) 85 1
  two : ∀ g h i s, horizontalData g h i s → interior g h i s=246 → augmentable g h i s →
    Reduction (board g h i s) 85 2

private theorem distinct (g : Graph) (h i : Axis) (s : Bool) :
    (board g h i s).sites.Nodup := by
  exact (List.nodup_range.filter _).filter _

theorem rigid (cube : Quarter69.UpperInputs) (wide : WideUpper) (cover : Coverage)
    (g : Graph) (sq : free g) (h i : Axis) (hi : h≠i) (s : Bool)
    (prof : Paper70.ProfileA g h) (holes : Relabel67.holeCount g h i s=12) :
    interior g h i s=246 ∧ interior g h i (!s)=264 ∧ ¬augmentable g h i s := by
  have extra : ∃ j : Axis, h≠j ∧ i≠j := by
    by_cases a : h≠0 ∧ i≠0
    · exact ⟨0,a⟩
    by_cases b : h≠1 ∧ i≠1
    · exact ⟨1,b⟩
    have pt : ∀ (x y : Fin 8), ¬ (x≠0 ∧ y≠0) → ¬ (x≠1 ∧ y≠1) →
        x≠2 ∧ y≠2 := by decide +kernel
    exact ⟨2,pt h i a b⟩
  obtain ⟨j,hj,ij⟩ := extra
  have sum:=ShoreLower69.shoreSum g h i j s false ⟨hi,hj,ij⟩ prof.2
  have lo:=ShoreLower69.floor cube g sq h i j s false ⟨hi,hj,ij⟩ prof.2
  rw [←interior_eq_shore _ _ _ _ _ _ ⟨hi,hj,ij⟩] at lo
  rw [←interior_eq_shore g h i j s false ⟨hi,hj,ij⟩,
      ←interior_eq_shore g h i j (!s) false ⟨hi,hj,ij⟩] at sum
  obtain ⟨data,ok⟩:=actual g sq h i hi s prof holes
  have heavy:=data.2.2.1
  have ceiling:=wide g sq h i hi s (by omega)
  have never (k : Nat) (r : Reduction (board g h i s) 85 k) : False :=
    noExpansion r (distinct g h i s) _ _ _ ok
  have p : interior g h i s≠248 := fun eq=> never 0 (cover.full g h i s data eq)
  have q : interior g h i s≠247 := fun eq=> never 1 (cover.one g h i s data eq)
  have v : interior g h i s=246 := by omega
  exact ⟨v,by omega,fun h' => never 2 (cover.two g h i s data v h')⟩

#print axioms pack
#print axioms noExpansion
#print axioms rigid
end Paper72
