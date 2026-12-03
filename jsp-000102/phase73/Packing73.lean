import Paper72
namespace Packing73
open Charge72 Joint72 Paper72
set_option maxHeartbeats 1800000

def packing (c : Constraints) (T K : Nat) :=
  ∃ p q u : Partition c.sites, valid c.left [] p ∧ valid c.right [] q ∧ valid c.far [] u ∧
    ∃ W : Mask, exposedSet p W ∧ exposedSet q W ∧ exposedSet u W ∧
      (p.bound+q.bound < T ∨ u.bound < K ∨
        p.bound+q.bound+u.bound < T+K+weight c.sites (both c.H W))

private theorem ok (v : respects r x) (t : Partition l)
    (a : valid r [] t) : t.accepts x := by
  refine ⟨?_,fun i m => by have := a.2 i m; simp at this⟩
  intro p m
  cases e:x p.1
  · simp
  · simp [v _ _ (a.1 p m) e]

theorem pack (c : Constraints) (T K : Nat) (bad : packing c T K)
    (x y z : Mask) (e : legal c T x y z) (sz : K ≤ weight c.sites z) : False := by
  obtain ⟨p,q,u,a,b,d,W,i,j,k,n⟩:=bad
  obtain ⟨v,px,py,pz,xy,_⟩:=e
  have first:=charge c.sites p x W (ok px p a) (fun t h m => (i t m h).elim)
  have other:=charge c.sites q y W (ok py q b) (fun t h m => (j t m h).elim)
  have last:=charge c.sites u z W (ok pz u d) (fun t h m => (k t m h).elim)
  have loss:=conflict c.sites c.H x y z W W W v
  have same : inter c.H W W W=both c.H W := by
    funext t
    unfold inter both
    cases W t <;> simp
  rw [same] at loss
  omega

inductive Reduction : Constraints → Nat → Nat → Prop
| done {c T k} (bad : packing c T 37) : Reduction c T k
| left {c T k} (a : Nat) (r : Rel) (h : strengthen c.left a r)
    (tail : Reduction {c with left:=r} (T-1) k) : Reduction c T (k+1)
| right {c T k} (a : Nat) (r : Rel) (h : strengthen c.right a r)
    (tail : Reduction {c with right:=r} (T-1) k) : Reduction c T (k+1)

theorem undo (e : Reduction c T k) (nd : c.sites.Nodup)
    (x y z : Mask) (ok : legal c T x y z) (sz : 37 ≤ weight c.sites z) : False := by
  induction e generalizing x y z with
  | done bad => exact pack _ _ _ bad x y z ok sz
  | left i r h _ ih =>
    exact ih nd (disable x i) y z (parentLeft _ nd i r h x y z ok) sz
  | right i r h _ ih =>
    exact ih nd x (disable y i) z (parentRight _ nd i r h x y z ok) sz

#print axioms pack
#print axioms undo
end Packing73
