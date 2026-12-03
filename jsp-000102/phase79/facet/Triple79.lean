import Std
namespace Triple79
set_option maxRecDepth 4000
set_option maxHeartbeats 1000000

/-- Holes in 35 physical six-cube charts in the order in the atlas.
    Bits 0 and 1 of the site index are the two count-20 coordinates. -/
def masks : List Nat := [1611170064,1611170064,1611170064,1611170064,2416198176,2416198176,1611170064,1611170064,1611170064,1611170064,2416198176,1611170064,1611170064,1611170064,1611170064,1611170064,1611170064,2416198176,1610684544,1076102016,2416059456,2416059456,1611170064,2416198176,2416198176,2416198176,1073944704,1611170064,1611170064,2416198176,2416198176,2416198176,1611170064,1611170064,2416198176]

def sites (m p : Nat) : List Nat :=
  (List.range 8).filter fun y => m / 2^(4*y+p) % 2 == 1

def antipodal (m p : Nat) : Bool :=
  match sites m p with
  | [x,y] => x+y == 7
  | _ => false

def number (m : Nat) := ((List.range 4).filter (antipodal m)).length

theorem finite : masks.length=35 ∧ masks.all (fun m => number m == 1)=true := by
  decide +kernel

theorem excludes (m : Nat) (cover : m∈masks) (doubles : 2≤number m) : False := by
  have it := List.all_eq_true.mp finite.2 m cover
  have eq : number m=1 := eq_of_beq it
  omega

theorem deficits (o x y z : Nat)
    (sum:o+x+y+z=3) (a:131≤130+x) (b:131≤130+y) (c:131≤130+z) :
    o=0 ∧ x=1 ∧ y=1 ∧ z=1 := by omega
#print axioms finite
#print axioms excludes
#print axioms deficits
end Triple79

