import Std
namespace Pair77

structure Cell where
  -- Selected heavy slots in a four-point block.
  a : Bool
  b : Bool
  c : Bool
  d : Bool
  -- Numbers of selected edges on each of the four pairs of light copies.
  x : Nat
  y : Nat
  z : Nat
  t : Nat

def sides (C:Cell) := C.x+C.y+C.z+C.t
def cap (a b:Bool) := if a && b then 1 else 2
def legal (C:Cell) := sides C ≤ 6 ∧ C.x ≤ cap C.a C.b ∧ C.y ≤ cap C.c C.d ∧
    C.z ≤ cap C.a C.c ∧ C.t ≤ cap C.b C.d

def missing (C:Cell) := (!C.a).toNat+(!C.b).toNat+(!C.c).toNat+(!C.d).toNat
def mixed (C:Cell) (v:Fin 3) :=
  if v.val=0 then (C.a.xor C.b).toNat+(C.c.xor C.d).toNat
  else if v.val=1 then (C.a.xor C.c).toNat+(C.b.xor C.d).toNat
  else (C.a.xor C.d).toNat+(C.b.xor C.c).toNat

private def cost (a b c d:Bool) :=
  min 6 (cap a b + cap c d + cap a c + cap b d)
theorem localPrice (C:Cell) (v w:Fin 3) (ne:v≠w) (ok:legal C) :
    2*sides C ≤ 8+missing C+2*mixed C v+mixed C w := by
  have key : ∀ a b c d : Bool, ∀ v w:Fin 3, v≠w →
     let J:Cell := ⟨a,b,c,d,0,0,0,0⟩
     2*cost a b c d ≤ 8+missing J+2*mixed J v+mixed J w := by decide +kernel
  have g:=key C.a C.b C.c C.d v w ne
  change 2*cost C.a C.b C.c C.d ≤ 8+missing C+2*mixed C v+mixed C w at g
  unfold legal sides at ok
  unfold sides
  unfold cost at g
  omega

def sum (L:List Cell)(f:Cell→Nat):Nat := (L.map f).sum
theorem aggregate (L:List Cell)(v w:Fin 3)(ne:v≠w)(ok:∀ C∈L,legal C):
    2*sum L sides ≤ 8*L.length+sum L missing+
      2*sum L (fun C=>mixed C v)+sum L (fun C=>mixed C w):=by
  induction L with
  | nil => simp [sum]
  | cons c cs ih =>
    have p:=localPrice c v w ne (ok c (by simp))
    have q:=ih (fun d hd=>ok d (by simp [hd]))
    simp [sum] at q ⊢
    omega

theorem profile (L:List Cell)(v w:Fin 3)(ne:v≠w)(ok:∀ C∈L,legal C)
    (n:L.length=32)(holes:sum L missing=40)(count:sum L sides=170):
    44≤2*sum L (fun C=>mixed C v)+sum L (fun C=>mixed C w):=by
  have p:=aggregate L v w ne ok
  omega

theorem separated (v w:Nat)(dv:v%2=0)(dw:w%2=0)(h:44≤2*v+w):
    32≤2*v ∨ 32≤2*w:=by omega

#print axioms localPrice
#print axioms profile
#print axioms separated
end Pair77
