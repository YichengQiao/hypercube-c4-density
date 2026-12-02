import Wedge

namespace Target56
open Wedge56
set_option maxRecDepth 60000
set_option maxHeartbeats 4000000

def blank (G : Graph) : Face → Nat
  | (a,b,c,d) => (!(G a || G b || G c || G d)).toNat
def opposite (G : Graph) : Face → Nat
  | (a,b,c,d) => ((G a && G d && !(G b || G c)) ||
                   (G b && G c && !(G a || G d))).toNat
def degree (G : Graph) (v : Nat) := total (star v) (fun e => (G e).toNat)
def charge (d : Nat) := (d-5)*(d-6)/2 + (5-d)*(6-d)/2

theorem leTotal (xs : List α) (a b : α → Nat) (h : ∀ x∈xs, a x ≤ b x) :
    total xs a ≤ total xs b := by
  induction xs with
  | nil => exact Nat.le_refl 0
  | cons x xs ih =>
    exact Nat.add_le_add (h x (by simp)) (ih (fun y hy => h y (by simp [hy])))

theorem plusTotal (xs : List α) (a b : α → Nat) :
    total xs (fun x => a x + b x) = total xs a + total xs b := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change a x + b x + total xs _ = (a x + total xs a) + (b x + total xs b)
    rw [ih];omega

theorem timesTotal (xs : List α) (a : α → Nat) (k : Nat) :
    total xs (fun x => k*a x) = k*total xs a := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih =>
    change k*a x + total xs _ = k*(a x + total xs a)
    rw [ih,Nat.mul_add]

theorem constantTotal (xs : List α) (k : Nat) :
    total xs (fun _ => k) = k*xs.length := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih =>
    change k + total xs _ = k*(xs.length+1)
    rw [ih,Nat.mul_add];omega

theorem eqTotal (xs : List α) (a b : α → Nat) (h : ∀ x∈xs, a x = b x) :
    total xs a = total xs b := Nat.le_antisymm
  (leTotal xs a b (fun x hx => Nat.le_of_eq (h x hx)))
  (leTotal xs b a (fun x hx => Nat.le_of_eq (h x hx).symm))

private theorem squarePrice (G : Graph) (q : Face) (h : full G q=0) :
    total (corners q) (wedge G) + 1 + opposite G q = occupancy G q + blank G q := by
  rcases q with ⟨a,b,c,d⟩
  cases h1 : G a <;> cases h2 : G b <;> cases h3 : G c <;> cases h4 : G d <;>
    simp [blank,opposite,occupancy,boundary,corners,wedge,full,total,h1,h2,h3,h4] at *

theorem targetIdentity (G : Graph) (hc : ∀q∈faces,full G q=0)
    (he : countEdges G=683) :
    total vertices (fun v => charge (degree G v)) + total faces (opposite G) + 1 =
    total faces (blank G) := by
  let vw := fun v => total (pairs (star v)) (wedge G)
  have V : ∀v, vw v + 15 = charge (degree G v) + 5*degree G v := by
    intro v
    have d := sizeBound G (star v)
    change degree G v ≤ (star v).length at d
    have d' : degree G v<9 := by simpa [star,axes] using Nat.lt_succ_of_le d
    have tab : ∀ i : Fin 9, tri i.val + 15 = charge i.val + 5*i.val := by decide
    change total (pairs (star v)) (wedge G) + 15 = _
    rw [vertexPairs]
    exact tab ⟨degree G v,d'⟩
  have hv := eqTotal vertices _ _ (fun v _ => V v)
  rw [plusTotal,plusTotal,constantTotal,timesTotal] at hv
  have hs := eqTotal faces _ _ (fun q h => squarePrice G q (hc q h))
  rw [plusTotal,plusTotal,plusTotal,constantTotal] at hs
  let bit := fun e => (G e).toNat
  have hh := sumPerm bit hands
  have hi := sumPerm bit incidences
  have hw := sumPerm (wedge G) allCorners
  change total (vertices.flatMap star) bit = total (edges.flatMap fun e => List.replicate 2 e) bit at hh
  rw [sumFlat,repeated] at hh hi
  rw [sumFlat,sumFlat] at hw
  change total vertices (degree G) = 2*countEdges G at hh
  change total faces (occupancy G) = 7*countEdges G at hi
  change total faces (fun q => total (corners q) (wedge G)) = total vertices vw at hw
  have fl : faces.length=1792 := by decide
  have vl : vertices.length=256 := by decide
  rw [fl,hw,hi,he] at hs
  rw [vl,hh,he] at hv
  omega

#print axioms targetIdentity
end Target56
