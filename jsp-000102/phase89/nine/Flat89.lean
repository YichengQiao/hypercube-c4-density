import Std
namespace Flat89

abbrev Word := Nat → Bool
def count (es:List Nat) (x:Word) := (es.map (fun e => (x e).toNat)).sum
def flip (a b:Word) : Word := fun e => a e ^^ b e
def outside (a b:Word) : Word := fun e => a e && !b e
def common (a b:Word) : Word := fun e => a e && b e

private theorem sum_cons (e:Nat) (es:List Nat) (w:Word) :
    count (e::es) w = (w e).toNat + count es w := by simp [count]

theorem copy (es:List Nat) (a p:Word) :
    count es a + count es (flip a p) = count es p + 2*count es (outside a p) := by
  induction es with
  | nil => simp [count]
  | cons e es ih =>
    have h : (a e).toNat + (flip a p e).toNat =
        (p e).toNat + 2*(outside a p e).toNat := by
      unfold flip outside
      cases a e <;> cases p e <;> rfl
    simp only [sum_cons]
    omega

private theorem split (es:List Nat) (a p:Word) :
    count es (outside a p) + count es (common a p) = count es a := by
  induction es with
  | nil => simp [count]
  | cons e es ih =>
    have h : (outside a p e).toNat + (common a p e).toNat = (a e).toNat := by
      unfold outside common
      cases a e <;> cases p e <;> rfl
    simp only [sum_cons]
    omega

theorem transfer (es:List Nat) (a p:Word)
    (crossing:count es p = 9)
    (lower:15 ≤ count es a + count es (flip a p)) :
    3 ≤ count es (outside a p) ∧
    (count es (outside a p)=3 ↔ count es a + count es (flip a p)=15) := by
  have := copy es a p
  omega

theorem nested (es:List Nat) (a p:Word)
    (crossing:count es p = 9)
    (lower:15 ≤ count es a + count es (flip a p))
    (three:count es a ≤ 3) :
    count es a=3 ∧ count es (flip a p)=12 ∧ count es (common a p)=0 := by
  have := copy es a p
  have := split es a p
  omega

private theorem lowerSum (l:List Nat) (h:∀ x∈l,3≤x) : 3*l.length≤l.sum := by
  induction l with
  | nil => simp
  | cons x l ih =>
    have := h x (by simp)
    have := ih (fun t ht => h t (by simp [ht]))
    simp only [List.length_cons, List.sum_cons]
    omega

private theorem atEquality (l:List Nat) (h:∀ x∈l,3≤x)
    (he:3*l.length=l.sum) (v:Nat) (inl:v∈l) : v=3 := by
  induction l with
  | nil => simp at inl
  | cons x l ih =>
    have hs : ∀ t∈l,3≤t := fun t ht => h t (by simp [ht])
    have := h x (by simp)
    have := lowerSum l hs
    simp only [List.length_cons, List.sum_cons] at he
    rcases List.mem_cons.mp inl with r | r
    · omega
    · exact ih hs (by omega) r

theorem regular (loss:List Nat) (triple:Nat)
    (len:loss.length=12) (identity:loss.sum+2*triple=36)
    (noSmall:∀ x∈loss,3≤x) :
    triple=0 ∧ ∀ x∈loss, x=3 := by
  have := lowerSum loss noSmall
  exact ⟨by omega, atEquality loss noSmall (by omega)⟩

def total {α:Type} (l:List α) (f:α → Nat) := (l.map f).sum

private theorem addTotals {α:Type} (l:List α) (f g:α→Nat) :
    total l (fun e => f e+g e) = total l f + total l g := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    simp only [total,List.map_cons,List.sum_cons] at *
    omega

@[simp] private theorem zeroSum (es:List Nat) : (es.map (fun _ => 0)).sum = 0 := by
  induction es with
  | nil => rfl
  | cons _ es ih => simp [ih]

private theorem transposed (es:List Nat) (fs:List Word) (a:Word→Nat→Nat) :
    total es (fun e => total fs (fun f => a f e)) = total fs (fun f => total es (a f)) := by
  induction fs with
  | nil => simp [total]
  | cons x l ih =>
    change total es (fun e => a x e + total l (fun f => a f e)) =
      total es (a x)+total l (fun f => total es (a f))
    rw [addTotals, ih]

def contribution (es:List Nat) (f:Word) (e:Nat) : Nat :=
  if count es f % 2 = 0 then (f e).toNat else 0

def loss (es:List Nat) (fs:List Word) (e:Nat) := total fs (fun f => contribution es f e)
def triples (es:List Nat) (fs:List Word) := total fs (fun f => if count es f=3 then 1 else 0)
def score (es:List Nat) (fs:List Word) := total fs (fun f => count es f / 2)

private theorem oneFace (es:List Nat) (f:Word) (bound:count es f≤4) :
    total es (contribution es f) + 2*(if count es f=3 then 1 else 0) =
    2*(count es f/2) := by
  by_cases h:count es f%2=0
  · have all : contribution es f = (fun e => (f e).toNat) := by
      funext e; simp [contribution,h]
    rw [all]
    change count es f + _ = _
    split <;> omega
  · have all : contribution es f = (fun _ => 0) := by
      funext e; simp [contribution,h]
    rw [all]
    simp [total]
    split <;> omega

theorem incidence (es:List Nat) (fs:List Word) (bound:∀ f∈fs, count es f≤4) :
    total es (loss es fs) + 2 * triples es fs = 2 * score es fs := by
  change total es (fun e => total fs (fun f => contribution es f e)) + _ = _
  rw [transposed]
  induction fs with
  | nil => simp [total,triples,score]
  | cons x l ih =>
    have h := oneFace es x (bound x (by simp))
    have h' := ih (fun y hy => bound y (by simp [hy]))
    simp only [total,triples,score,List.map_cons,List.sum_cons] at *
    omega

theorem regularFaces (es:List Nat) (fs:List Word)
    (len:es.length=12) (bound:∀ f∈fs, count es f≤4)
    (sum:score es fs=18) (minLoss:∀ e∈es,3≤loss es fs e) :
    triples es fs=0 ∧ ∀ e∈es,loss es fs e=3 := by
  have h := incidence es fs bound
  rw [sum] at h
  have minL : ∀ x∈es.map (loss es fs),3≤x := by
    intro x hx
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hx
    exact minLoss e he
  have z := regular (es.map (loss es fs)) (triples es fs) (by simp [len]) h minL
  exact ⟨z.1,fun e he => z.2 _ (List.mem_map.mpr ⟨e,he,rfl⟩)⟩

#print axioms regularFaces
#print axioms transfer
#print axioms nested
#print axioms regular
end Flat89
