import Balance69
namespace Tables70
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

abbrev Key := Nat × List Nat

def parse (s : String) : List (List Nat) :=
  ((s.splitOn "\n").filter (fun l => !l.isEmpty)).map
    (fun l => (l.splitOn " ").map String.toNat!)

def key (r : List Nat) : Key := (r[0]!, (r.drop 1).take 6)
def positive := parse (include_str "positive.txt")
def charts := (parse (include_str "charts70.txt")).map key
def rows := parse (include_str "rows70.txt")
def realized := positive.map key

def position (p : List Nat) (t x : Nat) :=
  t ^^^ ((List.range 6).map fun j => if x.testBit j then 2^p[j]! else 0).sum

def moves (h k : Nat) (p : List Nat) (t : Nat) : Bool :=
  p.length == 6 && (List.range 6).all (fun j => p.contains j) && t < 64 &&
  (List.range 64).all (fun x => h.testBit x == k.testBit (position p t x))

def carries (src dst : Key) (p : List Nat) (t : Nat) : Bool :=
  moves src.1 dst.1 p t &&
  (List.range 6).all (fun j => src.2[j]! == dst.2[p[j]!]!)

def balanced (h : Nat) : Bool :=
  (List.range 6).all fun j =>
    Balance69.half h j false == 6 && Balance69.half h j true == 6

def shape (r : List Nat) : Bool :=
  let h := (key r).1
  let t := r[14]!
  let seed := [0x71880e0000118,0x118600180061880][r[15]!]!
  r[15]! < 2 && moves seed h (r.drop 17) r[16]! &&
  balanced h && Balance69.periods h == [t] &&
  (Balance69.weight t == 5 || Balance69.weight t == 6)

def squares (g : Array Nat) : Bool :=
  (List.range 7).all fun i => (List.range i).all fun j =>
    (g[i]! &&& g[j]! &&& Atlas69.swap g[j]! i &&& Atlas69.swap g[i]! j) == 0

def test (r : List Nat) : Bool :=
  let g := ((r.drop 7).take 7).toArray
  let q := (key r).2 ++ [52]
  r.length == 23 && q.sum == 299 && Balance69.holes g == (key r).1 &&
  ((List.range 7).all fun i => g[i]! < 2^128 &&
    Atlas69.swap g[i]! i == g[i]! && Atlas69.pop g[i]! == 2*q[i]!) &&
  squares g && shape r

theorem witnesses : realized.length = 20 ∧
    (realized.map Prod.snd).eraseDups.length = 11 ∧
    positive.all test = true := by native_decide

def selected (r : List Nat) := charts[r[7]!]!

def rowOK (r : List Nat) : Bool :=
  r.length == 15 && decide (r[7]! < charts.length) &&
  carries (selected r) (key r) (r.drop 9) r[8]! &&
  (!realized.contains (selected r) || balanced (key r).1)

theorem checked : rows.length = 8724 ∧ charts.length = 720 ∧
    rows.all rowOK = true := by native_decide

theorem mapped (r : List Nat) (mem : r ∈ rows) :
    selected r ∈ charts ∧ carries (selected r) (key r) (r.drop 9) r[8]! = true ∧
    (selected r ∈ realized → balanced (key r).1 = true) := by
  have x := List.all_eq_true.mp checked.2.2 r mem
  simp only [rowOK, Bool.and_eq_true, decide_eq_true_eq] at x
  obtain ⟨⟨⟨_,lt⟩,m⟩,yes⟩ := x
  refine ⟨?_,m,?_⟩
  · unfold selected
    rw [getElem!_pos charts (r[7]!) lt]
    exact List.getElem_mem _
  · intro z
    simpa [z] using yes

#print axioms witnesses
#print axioms checked
#print axioms mapped
end Tables70
