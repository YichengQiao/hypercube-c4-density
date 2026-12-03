import Bridge68

namespace ColumnGroup71
open Holes68 Holes68.Physical LocalCaps63
set_option maxRecDepth 20000
set_option maxHeartbeats 2500000

inductive Tag where
| basic (x : Term)
| gate (p : Nat)
| segment (d l r k : Nat)
deriving DecidableEq, BEq
abbrev Literal := Tag × Bool
def evaluate (h j : Nat) (a b : Mask) : Tag → Bool
| .basic x => interp h a b x
| .gate i => decide (i=j)
| .segment d l r k => decide (ct h a b d l+k ≤ ct h a b d r)
def hit (f : Tag → Bool) (x : Literal) := f x.1 == x.2
def deny (x : Literal) : Literal := (x.1,!x.2)
theorem hit_deny (f : Tag → Bool) (x : Literal) : hit f (deny x) = !hit f x := by
  cases x with | mk a b => cases ha:f a <;> cases b <;> simp [hit,deny,ha]

def point (h d l r k : Nat) : Literal :=
  if k=1 ∧ r=l+1 then (.basic (.atom (nxt h d l).1),(nxt h d l).2)
  else (.segment d l r k,true)

private theorem plus (f : ALo→Bool) (l m : List ALo) :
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
    rw [List.flatMap_cons,plus,List.length_append]
    change ((a e).toNat+(b e).toNat+pairCount es a b)+_ = _
    omega
private theorem ceiling (h : Nat) (g : List Nat) (a b : Mask)
    (free : squareFree h a b) (big : goalsMet g a b) (d : Nat) (hd : d<6) :
    ct h a b d (loss h d).length ≤ limit h g d := by
  obtain ⟨_,_,conf⟩:=(physical ids faces ends a b h.testBit).mp free
  have c:=counted h (col d) a b (by
    intro e he
    obtain ⟨j,hj,rfl⟩:=List.mem_map.mp he
    have t:=List.mem_range.mp hj
    exact conf _ (List.mem_range.mpr (by omega)))
  have t:=big d hd
  change pairCount (col d) a b + num (av a b) (loss h d) = (loss h d).length at c
  unfold ct limit
  rw [List.take_length]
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
private theorem less (f : ALo→Bool) (l : List ALo) (i j : Nat) (le : i≤j) :
    num f (l.take i)≤num f (l.take j) := by
  induction l generalizing i j with
  | nil => simp
  | cons a l ih =>
    cases i with
    | zero => simp [num]
    | succ i =>
      cases j with
      | zero => omega
      | succ j =>
        have t:=ih i j (by omega)
        simp only [List.take_succ_cons,num,List.map_cons,List.sum_cons] at t ⊢;omega
theorem valuePoint (h j : Nat) (a b : Mask) (d l r k : Nat) (bound : r≤(loss h d).length) :
    hit (evaluate h j a b) (point h d l r k)=decide (ct h a b d l+k ≤ ct h a b d r) := by
  by_cases v:k=1 ∧ r=l+1
  · obtain ⟨rfl,rfl⟩:=v
    have t : ct h a b d (l+1)=ct h a b d l + (av a b (nxt h d l)).toNat :=
      step (av a b) (loss h d) l (by omega)
    rw [point,if_pos ⟨rfl,rfl⟩,t]
    change av a b (nxt h d l)=_
    cases av a b (nxt h d l) <;> simp
  · simp [point,v,hit,evaluate]

inductive Line where
| base (r : Rule)
| sum (d l m r i k : Nat)
| ban (d k : Nat)
| guarded (i d k : Nat)
| choice

def liftLit (x : Lit) : Literal := (.basic x.1,x.2)
def baseOK : Rule → Bool
| .conflict _ | .faceA _ | .faceB _ | .gap1 _ => true
| _ => false
def clause (h : Nat) (gs : List (List Nat)) : Line → List Literal
| .base r => (rule h [] r).map liftLit
| .sum d l m r i k =>
    (if i=0 then [] else [deny (point h d l m i)]) ++
    (if k=0 then [] else [deny (point h d m r k)]) ++ [point h d l r (i+k)]
| .ban d k => [deny (point h d 0 (loss h d).length k)]
| .guarded i d k => [(.gate i,false),deny (point h d 0 (loss h d).length k)]
| .choice => (List.range gs.length).map (fun i=>(.gate i,true))
def okay (h : Nat) (gs : List (List Nat)) : Line → Bool
| .base r => baseOK r && valid h [] r
| .sum d l m r _ _ => decide (l≤m ∧ m≤r ∧ r≤(loss h d).length)
| .ban d k => d<6 && gs.all (fun g=>decide (limit h g d < k))
| .guarded i d k => decide (d<6 ∧ limit h (gs[i]?.getD []) d < k)
| .choice => true

theorem satisfied (h j : Nat) (gs : List (List Nat)) (a b : Mask)
  (hj:j<gs.length) (free : squareFree h a b) (big : goalsMet gs[j] a b)
  (line : Line) (hc : okay h gs line=true) :
  (clause h gs line).any (hit (evaluate h j a b))=true := by
  have stop (d k : Nat) (bound : d<6) (hk : limit h gs[j] d < k) :
      hit (evaluate h j a b) (deny (point h d 0 (loss h d).length k))=true := by
    have v:=ceiling h gs[j] a b free big d bound
    rw [hit_deny,valuePoint _ _ _ _ _ _ _ _ (by omega)]
    simp;omega
  cases line with
  | base r =>
    have b0:goalsMet [] a b:=by intro d _;simp
    have validR:valid h [] r=true:= (Bool.and_eq_true_iff.mp hc).2
    obtain ⟨l,hl,v⟩:=List.any_eq_true.mp (rulesTrue h [] a b free b0 r validR)
    exact List.any_eq_true.mpr ⟨liftLit l,List.mem_map.mpr ⟨l,hl,rfl⟩,v⟩
  | choice =>
    refine List.any_eq_true.mpr ⟨(.gate j,true),List.mem_map.mpr ⟨j,List.mem_range.mpr hj,rfl⟩,?_⟩
    simp [hit,evaluate]
  | ban d k =>
    simp only [okay,Bool.and_eq_true,decide_eq_true_eq] at hc
    have k0:=List.all_eq_true.mp hc.2 gs[j] (List.getElem_mem hj)
    simp [clause,stop d k hc.1 (of_decide_eq_true k0)]
  | guarded i d k =>
    by_cases eq:i=j
    · subst i
      simp [okay,List.getElem?_eq_getElem hj] at hc
      simp [clause,stop d k hc.1 hc.2]
    · simp [clause,hit,evaluate,eq]
  | sum d l m r i k =>
    simp only [okay,decide_eq_true_eq] at hc
    have u:ct h a b d l≤ct h a b d m := less _ _ _ _ hc.1
    have v:ct h a b d m≤ct h a b d r := less _ _ _ _ hc.2.1
    have x:=valuePoint h j a b d l m i (by omega)
    have y:=valuePoint h j a b d m r k hc.2.2
    have z:=valuePoint h j a b d l r (i+k) hc.2.2
    by_cases hi:i=0 <;> by_cases hk:k=0 <;>
      simp only [clause,hi,hk,if_true,if_false,List.any_append,List.any_cons,List.any_nil,
        Bool.or_false,Bool.false_or,hit_deny] at * <;>
      simp_all <;> omega
def asTag : List Nat → Tag
| [0,e] => .basic (.atom (.lo e))
| [1,e] => .basic (.atom (.hi e))
| [2,e] => .basic (.atom (.gap e))
| [3,i] => .gate i
| [4,d,l,r,k] => .segment d l r k
| _ => .gate 0
def asLine : List Nat → Line
| [0,e] => .base (.conflict e)
| [1,e] => .base (.gap1 e)
| [2,f] => .base (.faceA f)
| [3,f] => .base (.faceB f)
| [4,d,l,m,r,i,k] => .sum d l m r i k
| [5,d,k] => .ban d k
| [6,i,d,k] => .guarded i d k
| _ => .choice
def rows (s : String) := (parseRows s).map (List.map Int.toNat)
structure Sheet where
  board : Board
  goals : List (List Nat)
  tags : Array Tag
  lines : List Line
def readSheet (ix h : Nat) (goals core trace tags lines : String) : Sheet :=
  let p := packet ix h [] core "" "" trace
  ⟨{p with core:=p.full,ids:=(List.range p.full.length).map (·+1)},
    rows goals,((rows tags).map asTag).toArray,(rows lines).map asLine⟩
def named (p : Sheet) (i : Nat) := p.tags[i-1]?.getD (.gate 0)
def meaning (p : Sheet) (z : Int) : Literal := (named p z.natAbs,decide (0<z))
def certifiedSheet (p : Sheet) :=
    checked p.board && (p.lines.all (okay p.board.holes p.goals) &&
       decide (p.board.full.map (List.map (meaning p)) =
              p.lines.map (clause p.board.holes p.goals)))
theorem excludes (p : Sheet) (hp : certifiedSheet p=true) (g : List Nat)
  (mem : g∈p.goals) (a b : Mask) (free : squareFree p.board.holes a b) : ¬goalsMet g a b := by
  intro hg
  obtain ⟨j,hj,rfl⟩:= List.getElem_of_mem mem
  simp only [certifiedSheet,Bool.and_eq_true,decide_eq_true_eq] at hp
  apply fullUnsat p.board hp.1 (fun i=>evaluate p.board.holes j a b (named p i))
  intro cl hc
  have z : cl.map (meaning p)∈p.board.full.map (List.map (meaning p)) :=
    List.mem_map.mpr ⟨cl,hc,rfl⟩
  rw [hp.2.2] at z
  obtain ⟨r,hr,e⟩:=List.mem_map.mp z
  have s:=satisfied p.board.holes j p.goals a b hj free hg r (List.all_eq_true.mp hp.2.1 r hr)
  rw [e] at s
  obtain ⟨lit,hm,hh⟩:=List.any_eq_true.mp s
  obtain ⟨v,hv,rfl⟩:=List.mem_map.mp hm
  exact ⟨v,hv,beq_iff_eq.mp hh⟩
#print axioms excludes
end ColumnGroup71

