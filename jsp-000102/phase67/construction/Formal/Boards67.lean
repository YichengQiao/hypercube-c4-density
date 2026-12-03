import Keep67

namespace Keep67.Q8
set_option maxRecDepth 100000

-- 8*x+i, with the i-th bit of x zero, denotes the edge x -- x XOR 2^i.
def edges : List Nat := (List.range 2048).filter (fun e => !(e >>> 3).testBit (e &&& 7))
def seedMask := (include_str "seed.txt").trim.toNat!
def seed (e : Nat) := seedMask.testBit e

-- A span specifies the free axes. The canonical base is zero on those axes.
structure Face where
  span : Nat
  complement : Nat
  base : Nat
  capacity : Nat
  price : Nat
def dimension (span : Nat) : Nat := ((List.range 8).filter span.testBit).length
def extremalCap : Nat → Nat
  | 2 => 3 | 3 => 9 | 4 => 24 | 5 => 56 | 6 => 132 | _ => 0
def face (code price : Nat) : Face :=
  let span := code >>> 8
  ⟨span, 255 ^^^ span, code &&& 255, extremalCap (dimension span), price⟩
def inside (e : Nat) (f : Face) : Bool :=
  f.span.testBit (e &&& 7) && ((e >>> 3) &&& f.complement == f.base)
def good (f : Face) := f.span < 256 && f.base < 256 && f.span &&& f.base == 0 &&
    f.complement == 255 ^^^ f.span && 2 ≤ dimension f.span && dimension f.span ≤ 6 &&
    f.capacity == extremalCap (dimension f.span) && 0 < f.price

structure Board where
  u : Nat
  v : Nat
  numerator : Nat
  rows : List Face
def parse (line : String) : Board :=
  match (line.splitOn " ").map String.toNat! with
  | u :: v :: n :: rs => ⟨u, v, n, rs.map (fun t => face (t &&& 65535) (t >>> 16))⟩
  | _ => ⟨0, 0, 0, []⟩
def boards : List Board :=
  (((include_str "prices.txt").trim).splitOn "\n").map parse
def pairs : List (Nat × Nat) :=
  (List.range 8).flatMap (fun i => ((List.range 8).filter (i < ·)).map (fun j => (i,j)))
def keep (u v e : Nat) : Bool := seed e && ((e &&& 7) == u || (e &&& 7) == v)
def dual (b : Board) : Int :=
  sigma b.rows (fun f => (f.price : Int) * f.capacity) +
  sigma edges (fun e => correction 1000000 (incidenceLoad b.rows Face.price inside e) (keep b.u b.v e))
def audited (b : Board) : Bool :=
  b.rows.all good && dual b == (b.numerator : Int) &&
  682000040 ≤ b.numerator && b.numerator ≤ 682000109

theorem allPrices : boards.map (fun b => (b.u,b.v)) = pairs ∧
    boards.all audited = true ∧ (boards.map (fun b => b.rows.length)).sum = 19413 ∧
    (boards.map Board.numerator).min? = some 682000040 ∧
    (boards.map Board.numerator).max? = some 682000109 := by native_decide

def faceSum (pick : Nat → Bool) (f : Face) : Int :=
  sigma edges (fun e => if inside e f then flag (pick e) else 0)
-- The extremal bounds in dimensions 3 through 6 can be supplied independently.
def localBounds (pick : Nat → Bool) := ∀ f : Face, good f = true → faceSum pick f ≤ (f.capacity : Int)

theorem atMost682 (u v : Nat) (hpair : (u,v) ∈ pairs) (pick : Nat → Bool)
    (fixed : ∀ e ∈ edges, keep u v e = true → pick e = true)
    (bounds : localBounds pick) : sigma edges (fun e => flag (pick e)) ≤ 682 := by
  rw [← allPrices.1] at hpair
  obtain ⟨b, hb, eq⟩ := List.mem_map.mp hpair
  have uu : b.u = u := congrArg Prod.fst eq
  have vv : b.v = v := congrArg Prod.snd eq
  have ha := List.all_eq_true.mp allPrices.2.1 b hb
  simp [audited, Bool.and_eq_true] at ha
  have wr := weakDual edges b.rows 1000000 Face.price Face.capacity inside (keep b.u b.v) pick
    (by simpa [uu,vv] using fixed)
    (fun r hr => bounds r (ha.1.1.1 r hr))
  change 1000000 * sigma edges (fun e => flag (pick e)) ≤ dual b at wr
  omega

def squares : List Face := ((List.range 65536).filter (fun n =>
  dimension (n >>> 8) == 2 && ((n >>> 8) &&& (n &&& 255) == 0))).map (fun n => face n 1)
theorem witness : edges.length = 1024 ∧ squares.length = 1792 ∧
    sigma edges (fun e => flag (seed e)) = 682 ∧
    squares.all (fun f => faceSum seed f ≤ 3) = true := by native_decide

#print axioms atMost682
#print axioms witness
end Keep67.Q8
