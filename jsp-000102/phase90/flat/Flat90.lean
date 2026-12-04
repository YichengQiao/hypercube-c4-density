import Flat89
namespace Flat90
open Flat89

theorem transfer (es:List Nat) (a p:Word)
    (crossing:count es p = 13)
    (lower:15 ≤ count es a + count es (flip a p)) :
    1 ≤ count es (outside a p) ∧
    (count es (outside a p)=1 ↔ count es a + count es (flip a p)=15) := by
  have := copy es a p
  omega

private theorem plus {α:Type} (l:List α) (f g:α→Nat) :
    total l (fun e => f e+g e) = total l f + total l g := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    simp only [total,List.map_cons,List.sum_cons] at *
    omega

@[simp] private theorem zero {α:Type} (l:List α) : total l (fun _ => 0) = 0 := by
  induction l with
  | nil => rfl
  | cons x l ih => change 0 + total l (fun _ => 0) = 0; simp [ih]

private theorem transpose (es:List Nat) (fs:List Nat) (a:Nat→Nat→Nat) :
    total es (fun e => total fs (fun f => a f e)) = total fs (fun f => total es (a f)) := by
  induction fs with
  | nil => change total es (fun _ => 0) = 0; exact zero _
  | cons x l ih =>
    change total es (fun e => a x e + total l (fun f => a f e)) =
      total es (a x)+total l (fun f => total es (a f))
    rw [plus, ih]

private theorem mono (es:List Nat) (f g:Nat→Nat)
    (h:∀ x∈es, f x ≤ g x) : total es f ≤ total es g := by
  induction es with
  | nil => exact Nat.le_refl 0
  | cons e es ih =>
    have := h e (by simp)
    have := ih (fun x hx => h x (by simp [hx]))
    simp only [total, List.map_cons, List.sum_cons] at *
    omega

private theorem linear (es:List Nat) (f g a b:Nat→Nat)
    (h:∀ x∈es, 20+f x ≤ g x + 6*a x + 3*b x) :
    20*es.length+total es f ≤ total es g + 6*total es a + 3*total es b := by
  induction es with
  | nil => simp [total]
  | cons e es ih =>
    have := h e (by simp)
    have := ih (fun x hx => h x (by simp [hx]))
    simp only [total,List.length_cons,List.map_cons,List.sum_cons] at *
    omega

def cleanLinks (es:List Nat) (fs:List Word) (a:Nat→Nat→Nat)
    (marked:Word) (x y:Nat) : Nat :=
  if loss es fs y=3 ∧ marked y=false then a x y else 0

theorem redFork (es:List Nat) (fs:List Word) (a:Nat→Nat→Nat) (marked:Word)
    (len:es.length=14) (arity:∀ f∈fs, count es f≤4)
    (target:score es fs=23) (minLoss:∀ e∈es,3≤loss es fs e)
    (rows:∀ e∈es,total es (a e)=loss es fs e)
    (cols:∀ e∈es,total es (fun x=>a x e)=loss es fs e)
    (taint:count es marked ≤ 3*triples es fs) :
    ∃e∈es, loss es fs e = 3 ∧ 2≤total es (cleanLinks es fs a marked e) := by
  apply Classical.byContradiction
  intro neg
  let w := cleanLinks es fs a marked
  have bound := linear es (fun e=>total es (w e))
    (fun e=>total es (fun x=>w x e)) (loss es fs) (fun e=>(marked e).toNat) (by
      intro e he
      dsimp only
      have d := minLoss e he
      have h := rows e he
      have le := mono es (w e) (a e) (by
        intro x hx
        unfold w cleanLinks
        split <;> omega)
      by_cases t:loss es fs e=3
      · have u:total es (w e)≤1 := by
          by_cases h₂:2≤total es (w e)
          · exact False.elim (neg ⟨e,he,t,h₂⟩)
          · omega
        cases b:marked e with
        | false =>
          have wcol : (fun x => w x e)=(fun x => a x e) := by
            funext x; simp [w,cleanLinks,t,b]
          rw [wcol, cols e he]
          omega
        | true =>
          change 20 + total es (w e) ≤ total es _ + 6*loss es fs e + 3*1
          omega
      · omega)
  rw [transpose es es w] at bound
  have eqn := incidence es fs arity
  change total es (fun e => (marked e).toNat) ≤ 3*triples es fs at taint
  omega

#print axioms transfer
#print axioms redFork
end Flat90
