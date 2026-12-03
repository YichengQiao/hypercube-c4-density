import Sites71
namespace Matches71
open Sites71
abbrev Mask := Nat → Nat → Bool
def occupied (ab : Mask) (j : Nat) := sumOn sites (fun x => (ab j x).toNat)
def abCount (ab : Mask) := occupied ab 0 + occupied ab 1
def mask (r : Row) (j : Nat) := if j = 0 then r.ab0 else r.ab1
def m (r : Row) (j : Nat) := if j = 0 then r.m0 else r.m1
def inAB (r : Row) := sumOn (List.range 4) fun j =>
  sumOn (List.range 5) fun d => sumOn slots fun t => (bond r j d t).toNat
def X (k : Nat) := lo (k/16) (k%16)
def Y (k : Nat) := hi (k/16) (k%16)
def common (r : Row) (j k : Nat) :=
  bond r j (k/16) (k%16) && bond r (j+2) (k/16) (k%16)
def independent (r : Row) (ab : Mask) :=
  ∀ j, j < 2 → ∀ k, k < 80 →
  notFull (bond r j (k/16) (k%16)) (bond r (j+2) (k/16) (k%16))
    (ab j (X k)) (ab j (Y k)) = true
def endpoints (l : List Nat) := l.flatMap (fun k => [X k,Y k])
def remaining (l : List Nat) :=
  let ends := endpoints l
  sites.filter (fun x => !ends.contains x)
def valid (r : Row) (j : Nat) (l : List Nat) :=
  decide (l.length = m r j ∧ (endpoints l ++ remaining l).Perm sites ∧
           (remaining l).length + 2*l.length = 32) &&
  (l.all fun k => decide (k < 80) && common r j k)

theorem permute {l t : List Nat} (h : l.Perm t) (f : Nat → Nat) :
    sumOn l f = sumOn t f := by
  induction h with
  | nil => rfl
  | cons a hp ih => exact congrArg (fun x => f a + x) ih
  | swap a b l =>
    change f b + (f a + sumOn l f) = f a + (f b + sumOn l f)
    omega
  | trans h k p q => exact p.trans q
theorem concat (l t : List Nat) (f : Nat → Nat) :
    sumOn (l++t) f = sumOn l f + sumOn t f := by
  induction l with
  | nil => simp [sumOn]
  | cons a l ih =>
    change f a + sumOn (l++t) f = f a + sumOn l f + sumOn t f
    omega
theorem ones (l : List Nat) : sumOn l (fun _ => 1) = l.length := by
  induction l with
  | nil => rfl
  | cons a l h =>
    change 1 + sumOn l _ = l.length + 1
    rw [h]; omega
theorem matched (l : List Nat) (f : Nat → Nat)
    (h : ∀ k ∈ l, f (X k) + f (Y k) ≤ 1) : sumOn (endpoints l) f ≤ l.length := by
  induction l with
  | nil => simp [endpoints,sumOn]
  | cons a l ih =>
    have p := h a (by simp)
    have q := ih (fun i hi => h i (by simp [hi]))
    simp only [endpoints,List.flatMap_cons,List.cons_append,List.nil_append]
    change f (X a) + (f (Y a) + sumOn (endpoints l) f) ≤ l.length + 1
    omega

theorem oneMatch (r : Row) (ab : Mask) (j : Nat) (hj : j < 2)
    (ha : independent r ab) (l : List Nat) (hl : valid r j l = true) :
    occupied ab j + m r j ≤ 32 ∧
    (32 ≤ occupied ab j + m r j → ∀ x ∈ remaining l, ab j x = true) := by
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at hl
  obtain ⟨⟨hm,hp,hsize⟩,hh⟩ := hl
  let f := fun x => (ab j x).toNat
  have hb : ∀ x ∈ remaining l, f x ≤ 1 := by
    intro x _
    unfold f
    cases ab j x <;> decide
  have hrest := mono (remaining l) f (fun _ => 1) hb
  have hw := ones (remaining l)
  have hd := matched l f (by
    intro k hk
    have hs := List.all_eq_true.mp hh k hk
    simp only [common,Bool.and_eq_true,decide_eq_true_eq] at hs
    have ht := ha j hj k hs.1
    rw [hs.2.1,hs.2.2] at ht
    unfold f
    cases a : ab j (X k) <;> cases b : ab j (Y k) <;> simp_all [notFull])
  have ha' := (permute hp f).symm.trans (concat (endpoints l) (remaining l) f)
  change occupied ab j = _ at ha'
  constructor
  · omega
  · intro hu x hx
    have eq := tight (remaining l) f (fun _ => 1) hb (by omega) x hx
    change (ab j x).toNat = 1 at eq
    cases h : ab j x
    · simp [h] at eq
    · rfl
def words : Array (List (List Nat)) :=
  ((((include_str "matches.txt").splitOn "\n").filter (fun s => !s.isEmpty)).map
    fun line => (line.splitOn ";").map fun ms => (ms.splitOn " ").map String.toNat!).toArray
def cert (r : Row) (j : Nat) := words[r.ptr+j]!
def checked (r : Row) (j : Nat) :=
  let unused := (cert r j).flatMap remaining
  decide (cert r j ≠ []) && (cert r j).all (valid r j) &&
  (sites.all fun x => decide ((mask r j).testBit x = true → x ∈ unused))
def scan (r : Row) :=
  checked r 0 && checked r 1 && decide (inAB r + 64 = 262 + r.m0 + r.m1)
theorem scannedMatches : rows.all scan = true := by native_decide
theorem force (r : Row) (ab : Mask) (j : Nat) (hj : j < 2)
    (ha : independent r ab) (hc : checked r j = true) :
    occupied ab j + m r j ≤ 32 ∧
    (32 ≤ occupied ab j + m r j → ∀ x ∈ sites, (mask r j).testBit x = true → ab j x = true) := by
  simp only [checked,Bool.and_eq_true,decide_eq_true_eq] at hc
  obtain ⟨⟨hne,hv⟩,hc⟩ := hc
  have le : ∀ l ∈ cert r j, valid r j l = true := List.all_eq_true.mp hv
  constructor
  · cases e : cert r j with
    | nil => exact False.elim (hne e)
    | cons a l => exact (oneMatch r ab j hj ha a (le a (by simp [e]))).1
  · intro eq x hx ok
    have hin := (of_decide_eq_true (List.all_eq_true.mp hc x hx)) ok
    obtain ⟨l,hl,hm⟩ := List.mem_flatMap.mp hin
    exact (oneMatch r ab j hj ha l (le l hl)).2 eq x hm

def sitePhysical (r : Row) (ab : Mask) (x : Nat) (s : Join) :=
  notFull (!(r.dh.testBit x)) (!(r.bh.testBit x)) s.1.1 s.1.2 &&
  notFull (!(r.dh.testBit x)) (!(r.ch.testBit x)) s.2.1 s.2.2 &&
  notFull (ab 0 x) (r.ac0.testBit x) s.1.1 s.2.1 &&
  notFull (ab 1 x) (r.ac1.testBit x) s.1.2 s.2.2
def Physical (r : Row) : Prop :=
  ∃ ab : Mask, ∃ u : Nat → Join, ∃ a : Nat → Nat → Pair,
    independent r ab ∧
    262 ≤ inAB r + abCount ab ∧
    (∀ x ∈ sites, sitePhysical r ab x (u x) = true) ∧
    42 ≤ sumOn sites (fun x => size (u x).1) ∧
    85 ≤ abCount ab + sumOn sites (fun x => size (u x).2) ∧
    (∀ d, d < 5 → 85 ≤ elsewhere r d + sumOn slots (fun t => size (a d t))) ∧
    (∀ d, d < 5 → ∀ t ∈ slots, railOK r d t (a d t) = true) ∧
    (∀ d, d < 5 → ∀ t ∈ slots, linkOK r d t (u (lo d t)) (u (hi d t)) (a d t) = true)
theorem noMore (a a' b c d : Bool) (h : a' = true → a = true)
    (good : notFull a b c d = true) : notFull a' b c d = true := by
  cases a'
  · rfl
  · rw [h rfl] at good
    exact good
theorem addSum (l : List Nat) (u : Nat → Join) :
    sumOn l (fun x => total (u x)) =
    sumOn l (fun x => size (u x).1) + sumOn l (fun x => size (u x).2) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    change total (u a) + sumOn l _ = (size (u a).1 + sumOn l _) + (size (u a).2 + sumOn l _)
    rw [ih]
    unfold total
    omega
theorem noPhysical (r : Row) (hr : r ∈ rows) : ¬ Physical r := by
  intro ⟨ab,u,a,hind,hsize,hu,hb,hc,he,hk,hl⟩
  have chk := List.all_eq_true.mp scannedMatches r hr
  simp only [scan,Bool.and_eq_true,decide_eq_true_eq] at chk
  have f0 := force r ab 0 (by decide) hind chk.1.1
  have f1 := force r ab 1 (by decide) hind chk.1.2
  have y0 : occupied ab 0 + r.m0 ≤ 32 := f0.1
  have y1 : occupied ab 1 + r.m1 ≤ 32 := f1.1
  have eq := chk.2
  unfold abCount at hsize hc
  have t0 : 32 ≤ occupied ab 0 + r.m0 := by omega
  have t1 : 32 ≤ occupied ab 1 + r.m1 := by omega
  apply noCompletion r hr
  refine ⟨u,a,?_,?_,he,hk,hl⟩
  · intro x hx
    have k := hu x hx
    simp only [sitePhysical,Bool.and_eq_true] at k
    simp only [siteOK,Bool.and_eq_true]
    exact ⟨⟨k.1.1,noMore _ _ _ _ _ (f0.2 t0 x hx) k.1.2⟩,
        noMore _ _ _ _ _ (f1.2 t1 x hx) k.2⟩
  · rw [addSum]
    unfold target
    omega
#print axioms noPhysical
#print axioms oneMatch
#print axioms scannedMatches
end Matches71
