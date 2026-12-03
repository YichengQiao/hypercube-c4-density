import Check68
import LocalCaps63

namespace Holes68.Physical
open LocalCaps63
set_option maxRecDepth 100000
set_option maxHeartbeats 2500000

def ids := List.range 192
def col (d : Nat) := (List.range 32).map (32*d+·)
def slot (d x : Nat) := 32*d + x%2^d + x/2^(d+1)*2^d
def lower (e : Nat) := let d:=e/32; let t:=e%32; t%2^d + t/2^d*2^(d+1)
def ends (e : Nat) := (lower e,lower e + 2^(e/32))
def faces : List (List Nat) := (List.range 6).flatMap fun i => (List.range 6).flatMap fun j =>
  if i<j then ((List.range 64).filter (fun x=> !(x.testBit i) && !(x.testBit j))).map fun x =>
    [slot i x,slot j x,slot j (x+2^i),slot i (x+2^j)] else []
def squareFree (h : Nat) (a b : Mask) :=
  ∀ f ∈ gluedFaces ids faces ends, ∃ s ∈ f, selected a b h.testBit s = false
def goalsMet (goals : List Nat) (a b : Mask) :=
  ∀ d < 6, goals[d]?.getD 0 ≤ pairCount (col d) a b
def act (h e : Nat) := active ends h.testBit e

inductive Atom where | lo (e : Nat) | hi (e : Nat) | gap (e : Nat)
deriving BEq,DecidableEq
inductive Term where | atom (x : Atom) | pref (d i k : Nat)
deriving BEq,DecidableEq
abbrev ALo := Atom × Bool
abbrev Lit := Term × Bool
def truth (a b : Mask) : Atom → Bool
  | .lo e => a e | .hi e => b e | .gap e => !(a e || b e)
def av (a b : Mask) (x : ALo) := truth a b x.1 == x.2
def lsAt (h e : Nat) : List ALo :=
  if act h e then [(.gap e,true)] else [(.lo e,false),(.hi e,false)]
def loss (h d : Nat) := (col d).flatMap (lsAt h)
def num (ap : ALo → Bool) (ls : List ALo) := (ls.map (fun x=>(ap x).toNat)).sum
def ct (h : Nat) (a b : Mask) (d i : Nat) := num (av a b) ((loss h d).take i)
def interp (h : Nat) (a b : Mask) : Term→Bool
  | .atom x => truth a b x
  | .pref d i k => decide (k ≤ ct h a b d i)
def nxt (h d i : Nat) := (loss h d)[i]?.getD (.lo 0,false)
def neg (x : ALo) : Lit := (.atom x.1,!x.2)
def val (f : Term → Bool) (l : Lit) := f l.1 == l.2
def limit (h : Nat) (goals : List Nat) (d : Nat) := (loss h d).length - goals[d]?.getD 0

private theorem num_append (f : ALo→Bool) (l m : List ALo) :
    num f (l++m)=num f l+num f m := by
  induction l with
  | nil => simp [num]
  | cons a l ih => simp only [num,List.cons_append,List.map_cons,List.sum_cons] at ih ⊢;omega
private theorem counted (h : Nat) (l : List Nat) (a b : Mask)
    (c : ∀e∈l,act h e=true → a e=true → b e=false) :
    pairCount l a b + num (av a b) (l.flatMap (lsAt h)) = (l.flatMap (lsAt h)).length := by
  induction l with
  | nil => rfl
  | cons e es ih =>
    have t:=ih (fun k hk=>c k (by simp [hk]))
    have y:=c e (by simp)
    have z : (a e).toNat+(b e).toNat+num (av a b) (lsAt h e)=(lsAt h e).length := by
      cases he:act h e <;> cases ha:a e <;> cases hb:b e <;>
        simp [he,ha,hb,num,av,truth,lsAt] at y ⊢
    rw [List.flatMap_cons,num_append,List.length_append]
    change ((a e).toNat+(b e).toNat+pairCount es a b)+_ = _
    omega
private theorem step (f : ALo→Bool) (l : List ALo) (i : Nat) (hi : i<l.length) :
    num f (l.take (i+1))=num f (l.take i)+(f (l[i]?.getD (.lo 0,false))).toNat := by
  induction l generalizing i with
  | nil => simp at hi
  | cons a as ih =>
    cases i with
    | zero => simp [num]
    | succ j =>
      have t:=ih j (by simpa using hi)
      simp only [List.take_succ_cons,List.getElem?_cons_succ,num,List.map_cons,List.sum_cons] at t ⊢;omega
private theorem boundNum (f : ALo→Bool) (l : List ALo) (i : Nat) : num f (l.take i)≤num f l := by
  induction l generalizing i with
  | nil => simp [num]
  | cons a l ih =>
    cases i with
    | zero => simp [num]
    | succ n => have t:=ih n;simp only [List.take_succ_cons,num,List.map_cons,List.sum_cons] at t ⊢;omega

inductive Rule where
  | conflict (e : Nat) | gap1 (e : Nat) | gap2 (e : Nat) | gap3 (e : Nat)
  | faceA (i : Nat) | faceB (i : Nat)
  | start (d i : Nat) | carry (d i k : Nat) | inc (d i k : Nat)
  | stop (d i : Nat) | zero (d i : Nat)
def rule (h : Nat) (g : List Nat) : Rule → List Lit
  | .conflict e => [(.atom (.lo e),false),(.atom (.hi e),false)]
  | .gap1 e => [(.atom (.lo e),true),(.atom (.hi e),true),(.atom (.gap e),true)]
  | .gap2 e => [(.atom (.lo e),false),(.atom (.gap e),false)]
  | .gap3 e => [(.atom (.hi e),false),(.atom (.gap e),false)]
  | .faceA i => (faces[i]?.getD []).map fun e=>(.atom (.lo e),false)
  | .faceB i => (faces[i]?.getD []).map fun e=>(.atom (.hi e),false)
  | .start d i => [neg (nxt h d i),(.pref d (i+1) 1,true)]
  | .carry d i k => [(.pref d i k,false),(.pref d (i+1) k,true)]
  | .inc d i k => [neg (nxt h d i),(.pref d i k,false),(.pref d (i+1) (k+1),true)]
  | .stop d i => [neg (nxt h d i),(.pref d i (limit h g d),false)]
  | .zero d i => [neg (nxt h d i)]
def valid (h : Nat) (g : List Nat) : Rule → Bool
  | .conflict e => e<192 && act h e
  | .faceA i | .faceB i => i<faces.length
  | .start d i | .carry d i _ | .inc d i _ | .stop d i => d<6 && i<(loss h d).length
  | .zero d i => d<6 && i<(loss h d).length && limit h g d == 0
  | _ => true

private theorem flipVal (h : Nat) (a b : Mask) (q : ALo) :
  val (interp h a b) (neg q) = !av a b q := by
  cases q with | mk x s => cases v:truth a b x <;> cases s <;> simp [neg,av,val,interp,v]

theorem rulesTrue (h : Nat) (g : List Nat) (a b : Mask)
    (free : squareFree h a b) (big : goalsMet g a b) (r : Rule) (validR : valid h g r = true) :
    (rule h g r).any (val (interp h a b))=true := by
  obtain ⟨fa,fb,conf⟩:=(physical ids faces ends a b h.testBit).mp free
  have bound (d i : Nat) (hd : d<6) : ct h a b d i ≤ limit h g d := by
    have c:=counted h (col d) a b (by
      intro e he
      obtain ⟨j,hj,rfl⟩:=List.mem_map.mp he
      have t:=List.mem_range.mp hj
      exact conf _ (List.mem_range.mpr (by omega)))
    have z:=boundNum (av a b) (loss h d) i
    have t:=big d hd
    change pairCount (col d) a b + num (av a b) (loss h d) = (loss h d).length at c
    unfold ct limit
    omega
  have advance (d i : Nat) (hi : i<(loss h d).length) :
      ct h a b d (i+1)=ct h a b d i +(av a b (nxt h d i)).toNat :=
    step (av a b) _ i hi
  cases r with
  | conflict e =>
    simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at validR
    have v:=conf e (List.mem_range.mpr validR.1) validR.2
    cases ha:a e <;> cases hb:b e <;> simp [rule,val,interp,truth,ha,hb] at v ⊢
  | gap1 e | gap2 e | gap3 e => cases ha:a e <;> cases hb:b e <;> simp [rule,val,interp,truth,ha,hb]
  | faceA i =>
    have hi : i<faces.length := by simpa [valid] using validR
    obtain ⟨e,he,hh⟩:=fa faces[i] (List.getElem_mem hi)
    apply List.any_eq_true.mpr
    refine ⟨(.atom (.lo e),false),List.mem_map.mpr ⟨e,by simpa [List.getElem?_eq_getElem hi] using he,rfl⟩,?_⟩
    simp [val,interp,truth,hh]
  | faceB i =>
    have hi : i<faces.length := by simpa [valid] using validR
    obtain ⟨e,he,hh⟩:=fb faces[i] (List.getElem_mem hi)
    apply List.any_eq_true.mpr
    refine ⟨(.atom (.hi e),false),List.mem_map.mpr ⟨e,by simpa [List.getElem?_eq_getElem hi] using he,rfl⟩,?_⟩
    simp [val,interp,truth,hh]
  | start d i =>
    simp [valid] at validR
    have st:=advance d i validR.2
    simp only [rule,List.any_cons,List.any_nil,Bool.or_false,flipVal]
    change (!av a b (nxt h d i) || (decide (1≤ct h a b d (i+1))==true))=true
    cases z:av a b (nxt h d i) <;> simp [z] at st ⊢ <;> omega
  | carry d i k =>
    simp [valid] at validR
    have st:=advance d i validR.2
    change ((decide (k≤ct h a b d i)==false) || ((decide (k≤ct h a b d (i+1))==true) || false))=true
    simp;omega
  | inc d i k =>
    simp [valid] at validR
    have st:=advance d i validR.2
    simp only [rule,List.any_cons,List.any_nil,Bool.or_false,flipVal]
    change (!av a b (nxt h d i) || ((decide (k≤ct h a b d i)==false) || (decide (k+1≤ct h a b d (i+1))==true)))=true
    cases z:av a b (nxt h d i) <;> simp [z] at st ⊢ <;> omega
  | stop d i =>
    simp [valid] at validR
    have st:=advance d i validR.2
    have z:=bound d (i+1) validR.1
    simp only [rule,List.any_cons,List.any_nil,Bool.or_false,flipVal]
    change (!av a b (nxt h d i) || (decide (limit h g d≤ct h a b d i)==false))=true
    cases y:av a b (nxt h d i) <;> simp [y] at st ⊢ <;> omega
  | zero d i =>
    simp [valid] at validR
    have st:=advance d i validR.1.2
    have z:=bound d (i+1) validR.1.1
    rw [validR.2] at z
    simp only [rule,List.any_cons,List.any_nil,Bool.or_false,flipVal]
    cases y:av a b (nxt h d i) <;> simp [y] at st ⊢ <;> omega

structure Wire where
  tags : Array Term
  rules : List Rule
def termOf : List Int → Term
  | [0,e,_] => .atom (.lo e.toNat)
  | [1,e,_] => .atom (.hi e.toNat)
  | [2,e,_] => .atom (.gap e.toNat)
  | [d,i,k] => .pref (d.toNat-3) i.toNat k.toNat
  | _ => .atom (.lo 0)
def ruleOf : List Int → Rule
  | [0,_,e,_] => .conflict e.toNat
  | [1,_,e,_] => .gap1 e.toNat
  | [2,_,e,_] => .gap2 e.toNat
  | [3,_,e,_] => .gap3 e.toNat
  | [4,_,i,_] => .faceA i.toNat
  | [5,_,i,_] => .faceB i.toNat
  | [6,d,i,_] => .start d.toNat i.toNat
  | [7,d,i,k] => .carry d.toNat i.toNat k.toNat
  | [8,d,i,k] => .inc d.toNat i.toNat k.toNat
  | [9,d,i,_] => .stop d.toNat i.toNat
  | [_,d,i,_] => .zero d.toNat i.toNat
  | _ => .conflict 0
def wire (tags rules : String) : Wire :=
  ⟨((parseRows tags).map termOf).toArray,(parseRows rules).map ruleOf⟩
structure Wired where
  board : Board
  w : Wire
def lookup (p : Wired) (i : Nat) := p.w.tags[i-1]?.getD (.atom (.lo 0))
def decode (p : Wired) (z : Int) : Lit := (lookup p z.natAbs,decide (0<z))
def semantic (p : Wired) : Bool :=
  p.w.rules.all (valid p.board.holes p.board.goals) &&
    decide (p.board.full.map (List.map (decode p)) = p.w.rules.map (rule p.board.holes p.board.goals))
def certified (p : Wired) := checked p.board && semantic p

theorem graphToFormula (p : Wired) (hp : semantic p=true) (a b : Mask)
    (hf : squareFree p.board.holes a b) (hg : goalsMet p.board.goals a b) :
    Sat (fun i=>interp p.board.holes a b (lookup p i)) p.board.full := by
  simp only [semantic,Bool.and_eq_true,decide_eq_true_eq] at hp
  intro cl hc
  have z : cl.map (decode p)∈p.board.full.map (List.map (decode p)) := List.mem_map.mpr ⟨cl,hc,rfl⟩
  rw [hp.2] at z
  obtain ⟨r,hr,e⟩:=List.mem_map.mp z
  have s:=rulesTrue _ _ a b hf hg r (List.all_eq_true.mp hp.1 r hr)
  rw [e] at s
  obtain ⟨lit,hm,hh⟩:=List.any_eq_true.mp s
  obtain ⟨v,hv,rfl⟩:=List.mem_map.mp hm
  exact ⟨v,hv,beq_iff_eq.mp hh⟩
theorem physicalUnsat (p : Wired) (hp : certified p=true) (a b : Mask)
    (hf : squareFree p.board.holes a b) : ¬ goalsMet p.board.goals a b := by
  have h:=Bool.and_eq_true_iff.mp hp
  intro hg
  exact fullUnsat p.board h.1 _ (graphToFormula p h.2 a b hf hg)

theorem faceCounts : faces.length=240 ∧ (gluedFaces ids faces ends).length=672 := by decide +kernel
#print axioms graphToFormula
end Holes68.Physical
