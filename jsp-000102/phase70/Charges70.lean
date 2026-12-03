import Check68
namespace Charges70
open Holes68
set_option maxRecDepth 12000
set_option maxHeartbeats 1000000

abbrev Bits := Nat → Bool
abbrev EdgeBit := Nat × Bool
abbrev Pattern := List EdgeBit
abbrev Event := List Pattern

def sees (a : Bits) (e : EdgeBit) := a e.1 == e.2
def holds (a : Bits) (z : Event) := z.any (fun p => p.all (sees a))
def count (a : Bits) (l : List Event) := (l.map (fun z => (holds a z).toNat)).sum

structure Data where
  bad : Array Pattern
  buckets : Array (List Event)
  bounds : Array Nat

def events (d : Data) (b : Nat) := d.buckets[b]?.getD []
def limit (d : Data) (b : Nat) := d.bounds[b]?.getD 0
def ev (d : Data) (b i : Nat) := (events d b)[i]?.getD []
def admissible (d : Data) (a : Bits) :=
  (∀ p ∈ d.bad.toList, p.all (sees a) = false) ∧
  ∀ b, count a (events d b) ≤ limit d b

inductive Term where
  | base (n : Nat)
  | tick (b i : Nat)
  | pref (b i k : Nat)
deriving DecidableEq, BEq
abbrev Lit := Term × Bool
def ct (d : Data) (a : Bits) (b i : Nat) := count a ((events d b).take i)
def eval (d : Data) (a : Bits) : Term → Bool
  | .base n => a n
  | .tick b i => holds a (ev d b i)
  | .pref b i k => decide (k ≤ ct d a b i)
def val (d : Data) (a : Bits) (l : Lit) := eval d a l.1 == l.2
def missing (x : EdgeBit) : Lit := (.base x.1,!x.2)
def absent (d : Data) (b i : Nat) : Lit :=
  match ev d b i with
  | [[x]] => missing x
  | _ => (.tick b i,false)

private theorem miss (d : Data) (a : Bits) (x : EdgeBit) :
    val d a (missing x) = !sees a x := by
  rcases x with ⟨x,b⟩
  cases b <;> cases e:a x <;> simp [val,missing,eval,sees,e]

private theorem flip (d : Data) (a : Bits) (b i : Nat) :
    val d a (absent d b i) = !holds a (ev d b i) := by
  unfold absent
  split
  next x eq => simp [miss,eq,holds]
  next => simp [val,eval]

private theorem fail (d : Data) (a : Bits) (p : Pattern)
    (no : p.all (sees a) = false) :
    (p.map missing).any (val d a) = true := by
  induction p with
  | nil => simp at no
  | cons x p ih =>
    cases e : sees a x
    · simp [miss,e]
    · have f : p.all (sees a)=false := by simpa [e] using no
      simp only [List.map_cons,List.any_cons, ih f,Bool.or_true]

private theorem step (a : Bits) (l : List Event) (i : Nat) (hi : i < l.length) :
    count a (l.take (i+1)) = count a (l.take i) + (holds a (l[i]?.getD [])).toNat := by
  induction l generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
    cases i with
    | zero => simp [count]
    | succ j =>
      have e := ih j (by simpa using hi)
      simp only [List.take_succ_cons,List.getElem?_cons_succ,count,List.map_cons,List.sum_cons] at e ⊢
      omega

private theorem shorter (a : Bits) (l : List Event) (i : Nat) :
    count a (l.take i) ≤ count a l := by
  induction l generalizing i with
  | nil => simp [count]
  | cons x xs ih =>
    cases i with
    | zero => simp [count]
    | succ j =>
      have e := ih j
      simp only [List.take_succ_cons,count,List.map_cons,List.sum_cons] at e ⊢
      omega

inductive Rule where
  | forbid (j : Nat)
  | imply (b i j : Nat)
  | start (b i : Nat)
  | carry (b i k : Nat)
  | inc (b i k : Nat)
  | stop (b i : Nat)

def rule (d : Data) : Rule → List Lit
  | .forbid j => (d.bad[j]?.getD []).map missing
  | .imply b i j => ((ev d b i)[j]?.getD []).map missing ++ [(.tick b i,true)]
  | .start b i => [absent d b i,(.pref b (i+1) 1,true)]
  | .carry b i k => [(.pref b i k,false),(.pref b (i+1) k,true)]
  | .inc b i k => [absent d b i,(.pref b i k,false),(.pref b (i+1) (k+1),true)]
  | .stop b i => [absent d b i,(.pref b i (limit d b),false)]
def valid (d : Data) : Rule → Bool
  | .forbid j => j < d.bad.size
  | .imply b i j => j < (ev d b i).length
  | .start b i | .carry b i _ | .inc b i _ | .stop b i => i < (events d b).length

theorem sound (d : Data) (a : Bits) (good : admissible d a)
    (r : Rule) (ok : valid d r = true) : (rule d r).any (val d a) = true := by
  have advance (b i : Nat) (hi : i < (events d b).length) :
      ct d a b (i+1) = ct d a b i + (holds a (ev d b i)).toNat :=
    step a (events d b) i hi
  cases r with
  | forbid j =>
    have hi : j<d.bad.size := of_decide_eq_true ok
    have m : (d.bad[j]?.getD []) ∈ d.bad.toList := by
      rw [Array.getElem?_eq_getElem hi]
      simp
    exact fail d a _ (good.1 _ m)
  | imply b i j =>
    have hi : j<(ev d b i).length := of_decide_eq_true ok
    let p := (ev d b i)[j]?.getD []
    have m : p ∈ ev d b i := by
      simp only [p,List.getElem?_eq_getElem hi,Option.getD_some]
      exact List.getElem_mem _
    change ((p.map missing) ++ [(Term.tick b i,true)]).any (val d a) = true
    cases e : p.all (sees a)
    · rw [List.any_append,fail d a p e]
      rfl
    · have t : holds a (ev d b i)=true := List.any_eq_true.mpr ⟨p,m,e⟩
      simp [List.any_append,val,eval,t]
  | start b i =>
    have st := advance b i (of_decide_eq_true ok)
    simp only [rule,List.any_cons,List.any_nil,Bool.or_false,flip]
    cases e : holds a (ev d b i) <;> simp [val,eval,e] at st ⊢ <;> omega
  | carry b i k =>
    have st := advance b i (of_decide_eq_true ok)
    simp [rule,val,eval]
    omega
  | inc b i k =>
    have st := advance b i (of_decide_eq_true ok)
    simp only [rule,List.any_cons,List.any_nil,Bool.or_false,flip]
    cases e : holds a (ev d b i) <;> simp [val,eval,e] at st ⊢ <;> omega
  | stop b i =>
    have st := advance b i (of_decide_eq_true ok)
    have lim : ct d a b (i+1) ≤ limit d b :=
      Nat.le_trans (shorter a (events d b) (i+1)) (good.2 b)
    simp only [rule,List.any_cons,List.any_nil,Bool.or_false,flip]
    cases e : holds a (ev d b i) <;> simp [val,eval,e] at st ⊢ <;> omega

def tag : List Nat → Term
  | [0,j] => .base j
  | [1,b,i] => .tick b i
  | [_,b,i,k] => .pref b i k
  | _ => .base 0
def readRule : List Nat → Rule
  | [0,j] => .forbid j
  | [1,b,i,j] => .imply b i j
  | [2,b,i] => .start b i
  | [3,b,i,k] => .carry b i k
  | [4,b,i,k] => .inc b i k
  | [_,b,i] => .stop b i
  | _ => .forbid 0

structure Wire where
  tags : Array Term
  rules : List Rule

def wire (tags rules : String) : Wire :=
  ⟨((parseRows tags).map (fun l => tag (l.map Int.toNat))).toArray,
   (parseRows rules).map (fun l => readRule (l.map Int.toNat))⟩
def lookup (w : Wire) (i : Nat) := w.tags[i-1]?.getD (.base 0)
def decode (w : Wire) (z : Int) : Lit := (lookup w z.natAbs,decide (0<z))
def semantic (d : Data) (w : Wire) (f : List (List Int)) : Bool :=
  w.rules.all (valid d) && decide (f.map (List.map (decode w)) = w.rules.map (rule d))

theorem toFormula (d : Data) (w : Wire) (f : List (List Int))
    (check : semantic d w f = true) (a : Bits) (good : admissible d a) :
    Sat (fun i => eval d a (lookup w i)) f := by
  simp only [semantic,Bool.and_eq_true,decide_eq_true_eq] at check
  intro c hc
  have m : c.map (decode w) ∈ f.map (List.map (decode w)) := List.mem_map.mpr ⟨c,hc,rfl⟩
  rw [check.2] at m
  obtain ⟨r,hr,e⟩ := List.mem_map.mp m
  have s := sound d a good r (List.all_eq_true.mp check.1 r hr)
  rw [e] at s
  obtain ⟨lit,hm,hv⟩ := List.any_eq_true.mp s
  obtain ⟨v,h,rfl⟩ := List.mem_map.mp hm
  exact ⟨v,h,beq_iff_eq.mp hv⟩

#print axioms toFormula
end Charges70
