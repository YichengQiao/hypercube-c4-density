import Std

namespace Boundary61

/-- A recursively sliced indicator of the vertices of Q_n. -/
def Cube : Nat → Type
  | 0 => Bool
  | n+1 => Cube n × Cube n

def size : {n : Nat} → Cube n → Nat
  | 0,x => x.toNat
  | _+1,x => size x.1 + size x.2

def common : {n : Nat} → Cube n → Cube n → Nat
  | 0,x,y => (x && y).toNat
  | _+1,x,y => common x.1 y.1 + common x.2 y.2

def inside : {n : Nat} → Cube n → Nat
  | 0,_ => 0
  | _+1,x => inside x.1 + inside x.2 + common x.1 x.2

private theorem commonLe (n : Nat) (s t : Cube n) :
    common s t≤size s ∧ common s t≤size t := by
  induction n with
  | zero => cases s <;> cases t <;> decide
  | succ n ih =>
    have := ih s.1 t.1
    have := ih s.2 t.2
    simp only [size,common]
    omega

private theorem sizeLe (n : Nat) (s : Cube n) : size s≤2^n := by
  induction n with
  | zero => cases s <;> decide
  | succ n ih =>
    have h := ih s.1
    have h' := ih s.2
    simp only [size,Nat.pow_succ]
    omega

/-- This is the number of edges inside the first k vertices in binary numerical order. -/
def cap (k : Nat) : Nat := (#[0,0,1,2,4,5,7,9,12,13,15,17,20,22,25,28,32,33,35,37,40,42,45,48,52,54,57,60,64,67,71,75,80,81,83,85,88,90,93,96,100,102,105,108,112,115,119,123,128,130,133,136,140,143,147,151,156,159,163,167,172,176,181,186,192] : Array Nat)[k]?.getD 0

private theorem step : ∀ a b : Fin 33,
    cap a+cap b+min a.val b.val ≤ cap (a.val+b.val) := by decide

theorem internalBound (n : Nat) (hn : n≤6) (s : Cube n) : inside s≤cap (size s) := by
  induction n with
  | zero => cases s <;> decide
  | succ n ih =>
    have h1 := ih (by omega) s.1
    have h2 := ih (by omega) s.2
    have h3 := commonLe n s.1 s.2
    have v1 := sizeLe n s.1
    have v2 := sizeLe n s.2
    have pn : 2^n≤32 := Nat.pow_le_pow_right (by decide) (by omega : n≤5)
    have v3 := step ⟨size s.1,by omega⟩ ⟨size s.2,by omega⟩
    change cap (size s.1)+cap (size s.2)+min (size s.1) (size s.2) ≤ cap (size s.1+size s.2) at v3
    simp only [size,inside]
    omega

/-- Boundary = sum of vertex degrees minus two for every internal edge. -/
def lower (n k : Nat) := n*k - 2*cap k

theorem sixSlices : lower 6 15+lower 6 25=76 ∧ lower 6 20+lower 6 20=80 := by decide

/-- Flip both removed coordinates to put a 15- or 20-point half at bit one. -/
theorem fiveSlices : ∀ x : Fin 21, ∀ a b : Fin 2,
    let r := if a.val=0 then 15 else 20
    let c := if b.val=0 then 15 else 20
    let y := r-x.val
    let z := c-x.val
    let w := 40-r-c+x.val
    4≤x.val → 4≤y → 4≤z → 4≤w →
    (if r=c then (if r=15 then 66 else 56) else 68) ≤
      lower 5 x.val+lower 5 y+lower 5 z+lower 5 w := by decide

/-- Local square charging. mx,my mean missing heavy edges. -/
theorem squareCharge (mx my l r : Bool)
    (free : ¬(mx=false ∧ my=false ∧ l=true ∧ r=true)) :
    l.toNat+r.toNat+(mx&&my).toNat ≤ 1+mx.toNat+my.toNat := by
  cases mx <;> cases my <;> cases l <;> cases r <;> simp_all

theorem fiveFace (edges missing both : Nat)
    (fromSquares : edges+missing+both ≤112+5*missing)
    (dense : 128≤edges) : 4≤missing ∧ (129≤edges → 5≤missing) := by omega

theorem uniformFour (v bad : Nat) (h : 6*(2*bad+10*v)≥80*(7-v)+76*v)
    (hv : v≤7) : 10≤bad := by omega

#print axioms internalBound
#print axioms sixSlices
#print axioms fiveSlices
#print axioms squareCharge
#print axioms fiveFace
#print axioms uniformFour
end Boundary61
