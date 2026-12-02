import Std

namespace Facet60

/-- Edge marks on an arbitrary seven-cube facet, with local heavy axis 6. -/
structure E where
  axis : Fin 7
  base : Nat

def total (l : List α) (f : α → Nat) := (l.map f).sum
def row (e : E) (j : Fin 7) (b : Bool) : Nat :=
  (decide (e.axis≠j) && (e.base.testBit j.val == b)).toNat
def heavy (e : E) : Nat := (decide (e.axis.val=6)).toNat

def light : List (Fin 7) := [0,1,2,3,4,5]
def normals : List (Fin 7) := [0,1,2,3,4,5,6]

private theorem addSum (l : List α) (f g : α→Nat) :
    total l (fun x=>f x+g x)=total l f+total l g := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [total,List.map_cons,List.sum_cons] at ih ⊢
    omega

private theorem oneRow (e : E) (j : Fin 7) :
    row e j false + row e j true = (decide (e.axis≠j)).toNat := by
  cases ha : decide (e.axis≠j) <;> cases hb : e.base.testBit j.val <;> simp [row,ha,hb]

private theorem elementary : ∀ d : Fin 7,
    total normals (fun j=>(decide (d≠j)).toNat)=6 ∧
    total light (fun j=>(decide (d≠j)).toNat)=5+(decide (d.val=6)).toNat := by decide

def across (es : List E) (js : List (Fin 7)) : Nat :=
  total js (fun j=>total es (fun e=>row e j false)+total es (fun e=>row e j true))

private theorem nextEdge (e : E) (es : List E) (js : List (Fin 7)) :
    across (e::es) js = total js (fun j=>(decide (e.axis≠j)).toNat) + across es js := by
  unfold across
  rw [←addSum]
  apply congrArg List.sum
  apply List.map_congr_left
  intro j _
  simp only [total,List.map_cons,List.sum_cons]
  have := oneRow e j
  omega

/-- The two incidence counts for any list of retained edges in a physical seven-face.
    The list need only contain each edge once to interpret its length as the edge count. -/
theorem physicalRows (es : List E) : across es normals=6*es.length ∧
    across es light=5*es.length+total es heavy := by
  induction es with
  | nil => decide
  | cons e es ih =>
    rw [nextEdge,nextEdge,(elementary e.axis).1,(elementary e.axis).2]
    simp only [List.length_cons,total,List.map_cons,List.sum_cons,heavy] at ih ⊢
    omega

#print axioms physicalRows
end Facet60
