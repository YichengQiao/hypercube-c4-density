import Std
namespace Sites71
abbrev Pair := Bool × Bool
abbrev Join := Pair × Pair
def pairs : List Pair := [(false,false),(false,true),(true,false),(true,true)]
def joins : List Join := pairs.flatMap (fun a => pairs.map fun b => (a,b))
theorem containsPair (a : Pair) : a ∈ pairs := by
  obtain ⟨x,y⟩ := a
  cases x <;> cases y <;> decide
theorem containsJoin (a : Join) : a ∈ joins :=
  List.mem_flatMap.mpr ⟨a.1,containsPair a.1,List.mem_map.mpr ⟨a.2,containsPair a.2,rfl⟩⟩
def size (a : Pair) : Nat := a.1.toNat + a.2.toNat
def total (a : Join) : Nat := size a.1 + size a.2
def sumOn (l : List Nat) (f : Nat → Nat) := (l.map f).sum
theorem mono (l : List Nat) (f g : Nat → Nat)
    (h : ∀ x ∈ l, f x ≤ g x) : sumOn l f ≤ sumOn l g := by
  induction l with
  | nil => simp [sumOn]
  | cons a l ih =>
    have first := h a (by simp)
    have rest := ih (fun i hi => h i (by simp [hi]))
    exact Nat.add_le_add first rest
theorem tight (l : List Nat) (f g : Nat → Nat)
    (h : ∀ x ∈ l, f x ≤ g x) (he : sumOn l g ≤ sumOn l f) :
    ∀ x ∈ l, f x = g x := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have first := h a (by simp)
    have hl : ∀ x ∈ l, f x ≤ g x := fun i hi => h i (by simp [hi])
    have last := mono l f g hl
    change g a + sumOn l g ≤ f a + sumOn l f at he
    intro x hx
    rcases List.mem_cons.mp hx with eq | hx
    · subst x
      omega
    · exact ih hl (by omega) x hx
structure Row where
  dh : Nat
  bh : Nat
  ch : Nat
  m0 : Nat
  m1 : Nat
  ab0 : Nat
  ab1 : Nat
  ac0 : Nat
  ac1 : Nat
  axis : Nat
  slot : Nat
  -- Five words for each of A0,A1,B0,B1,C0,C1.
  rooms : List Nat
  ptr : Nat
  deriving Inhabited
def slots := List.range 16
def sites := List.range 32
def lo (d t : Nat) := t % (2^d) + (t / (2^d)) * (2^(d+1))
def hi (d t : Nat) := lo d t + 2^d
def target (r : Row) := 63 + r.m0 + r.m1
def bond (r : Row) (s d t : Nat) := (r.rooms[5*s+d]!).testBit t
def elsewhere (r : Row) (d : Nat) :=
  sumOn (List.range 6) fun s => sumOn slots fun t => (bond r s d t).toNat
def notFull (a b c d : Bool) := !(a && b && c && d)
def siteOK (r : Row) (x : Nat) (s : Join) :=
  notFull (!(r.dh.testBit x)) (!(r.bh.testBit x)) s.1.1 s.1.2 &&
  notFull (!(r.dh.testBit x)) (!(r.ch.testBit x)) s.2.1 s.2.2 &&
  notFull (r.ab0.testBit x) (r.ac0.testBit x) s.1.1 s.2.1 &&
  notFull (r.ab1.testBit x) (r.ac1.testBit x) s.1.2 s.2.2
def railOK (r : Row) (d t : Nat) (a : Pair) :=
  notFull (!(r.dh.testBit (lo d t))) (!(r.dh.testBit (hi d t))) a.1 a.2
def linkOK (r : Row) (d t : Nat) (s v : Join) (a : Pair) :=
  notFull (bond r 2 d t) a.1 s.1.1 v.1.1 &&
  notFull (bond r 3 d t) a.2 s.1.2 v.1.2 &&
  notFull (bond r 4 d t) a.1 s.2.1 v.2.1 &&
  notFull (bond r 5 d t) a.2 s.2.2 v.2.2

def Completion (r : Row) : Prop :=
  ∃ u : Nat → Join, ∃ a : Nat → Nat → Pair,
    (∀ x ∈ sites, siteOK r x (u x) = true) ∧
    target r ≤ sumOn sites (fun x => total (u x)) ∧
    (∀ d, d < 5 → 85 ≤ elsewhere r d + sumOn slots (fun t => size (a d t))) ∧
    (∀ d, d < 5 → ∀ t ∈ slots, railOK r d t (a d t) = true) ∧
    (∀ d, d < 5 → ∀ t ∈ slots, linkOK r d t (u (lo d t)) (u (hi d t)) (a d t) = true)

def cap (r : Row) (x : Nat) :=
  min (2+(r.dh.testBit x || r.bh.testBit x).toNat+(r.dh.testBit x || r.ch.testBit x).toNat)
    (4-(r.ab0.testBit x && r.ac0.testBit x).toNat-(r.ab1.testBit x && r.ac1.testBit x).toNat)
def rail (r : Row) (d t : Nat) :=
  1 + (r.dh.testBit (lo d t)).toNat + (r.dh.testBit (hi d t)).toNat
def limits (r : Row) := sites.all fun x => joins.all fun s =>
  decide (siteOK r x s = true → total s ≤ cap r x)
def conflict (r : Row) (d t : Nat) :=
  joins.all fun s => joins.all fun v => pairs.all fun a =>
    decide (siteOK r (lo d t) s = true → total s = cap r (lo d t) →
      siteOK r (hi d t) v = true → total v = cap r (hi d t) →
      size a = rail r d t → linkOK r d t s v a = false)
def corner (r : Row) (d t : Nat) :=
  decide (d < 5 ∧ t ∈ slots ∧ lo d t ∈ sites ∧ hi d t ∈ sites ∧
          elsewhere r d + sumOn slots (rail r d) ≤ 85) &&
  (slots.all fun j => pairs.all fun a => decide (railOK r d j a = true → size a ≤ rail r d j)) &&
  conflict r d t
def strict (r : Row) := decide (sumOn sites (cap r) < target r)
def check (r : Row) := limits r && decide (sumOn sites (cap r) ≤ target r) &&
    (strict r || corner r r.axis r.slot)

theorem sound (r : Row) (proof : check r = true) : ¬ Completion r := by
  intro ⟨u,a,hU,hcount,hcols,hrail,hlink⟩
  simp only [check,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at proof
  obtain ⟨⟨hc,hsmall⟩,hc'⟩ := proof
  have hupp : ∀ x ∈ sites, total (u x) ≤ cap r x := by
    intro x hx
    have k := List.all_eq_true.mp (List.all_eq_true.mp hc x hx) (u x) (containsJoin (u x))
    exact (of_decide_eq_true k) (hU x hx)
  rcases hc' with hf | he
  · have m := mono sites (fun x => total (u x)) (cap r) hupp
    have k : sumOn sites (cap r) < target r := of_decide_eq_true hf
    omega
  · let d := r.axis
    let t := r.slot
    change corner r d t = true at he
    simp only [corner,Bool.and_eq_true,decide_eq_true_eq] at he
    obtain ⟨⟨⟨hd,ht,hlo,hhi,hprice⟩,hr⟩,hbad⟩ := he
    have htight := tight sites (fun x => total (u x)) (cap r) hupp (Nat.le_trans hsmall hcount)
    have hbound : ∀ j ∈ slots, size (a d j) ≤ rail r d j := by
      intro j hj
      have k := List.all_eq_true.mp (List.all_eq_true.mp hr j hj) (a d j) (containsPair (a d j))
      exact (of_decide_eq_true k) (hrail d hd j hj)
    have col := hcols d hd
    have tprice := tight slots (fun j => size (a d j)) (rail r d) hbound (by omega) t ht
    have p := List.all_eq_true.mp hbad (u (lo d t)) (containsJoin _)
    have q := List.all_eq_true.mp p (u (hi d t)) (containsJoin _)
    have b := List.all_eq_true.mp q (a d t) (containsPair _)
    have no := (of_decide_eq_true b) (hU _ hlo) (htight _ hlo) (hU _ hhi) (htight _ hhi) tprice
    have yes := hlink d hd t ht
    exact Bool.noConfusion (yes.symm.trans no)

def parseRow (line : String) : Row :=
  let a := (line.splitOn " ").map String.toNat!
  ⟨a[0]!,a[1]!,a[2]!,a[3]!,a[4]!,a[5]!,a[6]!,a[7]!,a[8]!,a[9]!,a[10]!,a.drop 12,a[11]!⟩
def rows : List Row :=
  (((include_str "rows.txt").splitOn "\n").filter fun s => !s.isEmpty).map parseRow
theorem counts : rows.length = 448 ∧ (rows.filter strict).length = 440 := by native_decide
theorem scanned : rows.all check = true := by native_decide
theorem noCompletion (r : Row) (hr : r ∈ rows) : ¬ Completion r :=
  sound r (List.all_eq_true.mp scanned r hr)
#print axioms sound
#print axioms counts
#print axioms noCompletion
end Sites71
