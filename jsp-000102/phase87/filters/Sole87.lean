import Std
namespace Sole87

/-- Around an added edge: selected source arms, added arms, added opposite,
    and a list of directions covering every blocker. -/
structure Slot where
  l : Bool
  r : Bool
  x : Bool
  y : Bool
  z : Bool
  offer : Bool

/-- The source has odd square parity and omits the distinguished edge. -/
def opposite (s : Slot) : Bool := s.l == s.r
def both (s : Slot) : Bool := s.l && s.r
def unused (s : Slot) : Bool := s.offer && !(both s)
def diagonal (s : Slot) : Bool :=
  opposite s && !s.l && !s.r && !s.x && !s.y && !s.z
def legal (s : Slot) : Prop :=
  (both s = true → s.offer = true) ∧ (opposite s = true → s.z = false)
def cost (s : Slot) := (unused s).toNat + (diagonal s).toNat

theorem perSlot (s : Slot) (h : legal s) :
    s.l.toNat + s.r.toNat ≤ 1 + s.offer.toNat ∧
    s.offer.toNat ≤ s.l.toNat + cost s ∧
    s.offer.toNat ≤ s.r.toNat + cost s ∧
    1 + s.offer.toNat ≤ s.l.toNat + s.r.toNat + s.x.toNat + s.y.toNat + cost s := by
  obtain ⟨l,r,x,y,z,o⟩ := s
  revert h
  unfold legal
  revert l r x y z o
  decide +kernel

def cnt (f : Slot→Bool) (ws : List Slot) : Nat := (ws.map (fun s => (f s).toNat)).sum
def total (ws : List Slot) : Nat := (ws.map cost).sum

theorem sumSlots (ws : List Slot) (h : ∀s∈ws,legal s) :
    cnt Slot.l ws + cnt Slot.r ws ≤ ws.length + cnt Slot.offer ws ∧
    cnt Slot.offer ws ≤ cnt Slot.l ws + total ws ∧
    cnt Slot.offer ws ≤ cnt Slot.r ws + total ws ∧
    ws.length + cnt Slot.offer ws ≤ cnt Slot.l ws + cnt Slot.r ws +
       cnt Slot.x ws + cnt Slot.y ws + total ws := by
  induction ws with
  | nil => simp [cnt,total]
  | cons a ws ih =>
    have e := perSlot a (h a (by simp))
    have f := ih (by intro b hb; exact h b (by simp [hb]))
    simp only [cnt,total,List.map_cons,List.sum_cons,List.length_cons] at f ⊢
    omega

theorem price (ws : List Slot) (h : ∀s∈ws,legal s) (n : ws.length=7) :
    let t := cnt Slot.offer ws
    let u := cnt Slot.l ws
    let v := cnt Slot.r ws
    let x := 1 + cnt Slot.x ws
    let y := 1 + cnt Slot.y ws
    u+v ≤ 7+t ∧ max (max (t-u) (t-v)) (9+t-u-v-x-y) ≤ total ws := by
  have p := sumSlots ws h
  dsimp
  omega

#print axioms price
end Sole87
