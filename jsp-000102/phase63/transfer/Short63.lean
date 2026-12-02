import Transfer63
namespace Short63
open Transfer63
def vertical (g : Graph) (x : Nat) := g (8*x+7)
def hole (g : Graph) (x : Nat) := (!(vertical g x)).toNat
def broken (a b : Bool) := (a.xor b).toNat

private theorem pairLaw (a b x y : Bool) (sq : (a && b && x && y)=false) :
    2*(x.toNat+y.toNat)≤2+(!a).toNat+(!b).toNat+broken a b := by
  decide +revert +kernel

structure Cell where
  a : Bool
  b : Bool
  c : Bool
  d : Bool
  x : Bool
  y : Bool
  z : Bool
  t : Bool
  X : Bool
  Y : Bool
  Z : Bool
  T : Bool

def valid (s : Cell) := !(s.x && s.y && s.z && s.t || s.X && s.Y && s.Z && s.T ||
  s.a && s.b && s.x && s.X || s.c && s.d && s.y && s.Y ||
  s.a && s.c && s.z && s.Z || s.b && s.d && s.t && s.T)

def sides (s : Cell) := s.x.toNat+s.X.toNat+(s.y.toNat+s.Y.toNat)+
  (s.z.toNat+s.Z.toNat)+(s.t.toNat+s.T.toNat)
def holes (s : Cell) := (!s.a).toNat+(!s.b).toNat+(!s.c).toNat+(!s.d).toNat
def brokenDiagonals (s : Cell) := broken s.a s.d + broken s.b s.c

private theorem cellLaw (s : Cell) (ok : valid s=true) :
    sides s ≤4+holes s+brokenDiagonals s := by
  rcases s with ⟨a,b,c,d,x,y,z,t,X,Y,Z,T⟩
  decide +revert +kernel

def physical (g : Graph) (r : Nat) : Cell :=
  let v:=4*r
  let lo:=fun x k=>g (8*x+k)
  let hi:=fun x k=>g (8*(x+128)+k)
  ⟨vertical g v,vertical g (v+1),vertical g (v+2),vertical g (v+3),
    lo v 0,lo (v+2) 0,lo v 1,lo (v+1) 1,
    hi v 0,hi (v+2) 0,hi v 1,hi (v+1) 1⟩

/-- With 85 horizontal edges along the first coordinate and 40 crossing holes,
    at least two physical vertex pairs disagree on their crossing status. -/
theorem unitGap (g : Graph)
    (square : ∀r∈List.range 64,(vertical g (2*r) && vertical g (2*r+1) &&
      g (8*(2*r)) && g (8*(2*r+128)))=false)
    (count : tot (List.range 64) (fun r=>copies g (2*r,0))=85)
    (missing : tot (List.range 64) (fun r=>hole g (2*r)+hole g (2*r+1))=40) :
    2≤tot (List.range 64) (fun r=>broken (vertical g (2*r)) (vertical g (2*r+1))) := by
  have h : ∀r∈List.range 64,2*copies g (2*r,0)≤
      2+(hole g (2*r)+hole g (2*r+1))+broken (vertical g (2*r)) (vertical g (2*r+1)) := by
    intro r hr
    have hl:=pairLaw _ _ _ _ (square r hr)
    simpa [copies,hole,Nat.add_assoc] using hl
  have t:=totalLe _ _ _ h
  rw [totalMul,totalAdd,totalAdd,totalConst,List.length_range,count,missing] at t
  omega

/-- Two light directions of size 85 force at least two disagreeing pairs
    under diagonal translation in the 32 physical coordinate squares. -/
theorem diagonalGap (g : Graph) (square : ∀r∈List.range 32,valid (physical g r)=true)
    (count : tot (List.range 32) (fun r=>sides (physical g r))=170)
    (missing : tot (List.range 32) (fun r=>holes (physical g r))=40) :
    2≤tot (List.range 32) (fun r=>brokenDiagonals (physical g r)) := by
  have t:=totalLe _ _ _ (fun r hr=>cellLaw (physical g r) (square r hr))
  rw [totalAdd,totalAdd,totalConst,List.length_range,count,missing] at t
  omega

#print axioms unitGap
#print axioms diagonalGap
end Short63
