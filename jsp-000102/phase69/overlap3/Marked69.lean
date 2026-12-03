import Overlap69
namespace Marked69
open Quarter69 Overlap69
set_option maxRecDepth 12000
set_option maxHeartbeats 2000000

def data (s : String) := ((s.splitOn "\n").filter (· != "")).map
  (fun row=>((row.splitOn " ").map String.toNat!).toArray) |>.toArray
def roots := data (include_str "marked.txt")
def axis (j : Fin 6) (k : Nat) := if k=j.val then 5 else if k=5 then j.val else k
def point (j : Fin 6) (v : Nat) :=
  if v.testBit 5 == v.testBit j.val then v else v ^^^ (32 + 2^j.val)
/-- Delete the direction bit to obtain the physical slot number in the original atlas. -/
def cell (a : Fin 122) (j : Fin 6) (v k : Nat) :=
  let x:=point j v
  let i:=axis j k
  let t:=2^i
  (roots[a.val]![i]!).testBit (x%t+(x/(2*t))*t)
def high (a : Fin 122) (j : Fin 6) : Graph where
  on l i x := cell a j (x.val+32*l.toNat) i.val
  cross x := cell a j x.val 5

theorem scanned (a : Fin 122) (j : Fin 6) :
    vertical (high a j)=23 → weak (high a j)≤1 := by native_decide +revert

theorem catalogueBound (a : Graph) (id : Fin 122) (axis : Fin 6)
    (s : Join) (fa : Free a) (fb : Free (high id axis)) (c : Clean a (high id axis) s)
    (h : holes a=3) (e : horizontal a=95) (v : vertical (high id axis)=23) :
    joinSize s≤40 :=
  Overlap69.bound a _ s fa fb c h e v (scanned id axis v)

def exhibit := data (include_str "witness.edges")
def has (x d : Nat) := exhibit.any (fun r=>r[0]! == x && r[1]! == x+d)
def room (k : Nat) : Graph where
  on l i x := has (64*k+32*l.toNat+x.val) (2^i.val)
  cross x := has (64*k+x.val) 32
def joins : Join := fun l x=>has (32*l.toNat+x.val) 64
theorem sharp :
    holes (room 0)=3 ∧ horizontal (room 0)=95 ∧
    vertical (room 1)=23 ∧ horizontal (room 1)=109 ∧ weak (room 1)≤1 ∧
    joinSize joins=40 ∧ Free (room 0) ∧ Free (room 1) ∧ Clean (room 0) (room 1) joins :=by
  have c : Clean (room 0) (room 1) joins:=by constructor <;> native_decide
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,c⟩ <;> (try unfold Free) <;> native_decide

#print axioms scanned
#print axioms catalogueBound
#print axioms sharp
end Marked69
