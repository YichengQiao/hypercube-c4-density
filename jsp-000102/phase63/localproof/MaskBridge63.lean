import LocalCaps63
import Mask107

namespace MaskBridge63
open LocalCaps63
set_option maxRecDepth 18000
set_option maxHeartbeats 2500000

def slots : List (Nat×Nat) := (List.range 5).flatMap fun k =>
  ((List.range 32).filter (fun x=> !(x.testBit k))).map fun x=>(x,x+2^k)
def ids := List.range 80
def ends (e : Nat) := slots[e]?.getD (0,0)
def hole : Mask := fun x=>(18575904:Nat).testBit x
def act := active ends hole
def faces : List (List Nat) := (List.range 5).flatMap fun i=>(List.range 5).flatMap fun j=>
  if i<j then ((List.range 32).filter (fun x=> !(x.testBit i) && !(x.testBit j))).map (fun x=>
    ids.filter fun e=>let m:=2^i+2^j
                      let p:=ends e
                      (p.1 &&& (31-m))==x && (p.2 &&& (31-m))==x)
  else []

abbrev Term := Nat×Nat×Nat
abbrev Lit := Term×Bool
def lo (e : Nat) : Term := (0,e,0)
def hi (e : Nat) : Term := (1,e,0)
def gap (e : Nat) : Term := (2,e,0)
def pref (i k : Nat) : Term := (3,i,k)
def term (a b : Mask) (u : Term) := match u.1 with
  | 0 => a u.2.1
  | 1 => b u.2.1
  | _ => !(a u.2.1 || b u.2.1)
def val (f : Term→Bool) (l : Lit) := f l.1 == l.2
def lossesAt (e : Nat) : List Lit := if act e then [(gap e,true)] else [(lo e,false),(hi e,false)]
def losses := ids.flatMap lossesAt
def count (f : Term→Bool) (ls : List Lit) := (ls.map fun l=>(val f l).toNat).sum
def num (a b : Mask) (i : Nat) := count (term a b) (losses.take i)
def interp (a b : Mask) (u : Term) :=
  if u.1=3 then decide (u.2.2≤num a b u.2.1) else term a b u
def next (i : Nat) := losses[i]?.getD (lo 0,false)
def flip (l : Lit) : Lit := (l.1,!l.2)
def unitCost (e : Nat) : Nat := if act e then 1 else 2

private theorem countAppend (f : Term→Bool) (l m : List Lit) : count f (l++m)=count f l+count f m := by
  induction l with
  | nil => simp [count]
  | cons a l ih => simp only [count,List.cons_append,List.map_cons,List.sum_cons] at ih ⊢;omega

private theorem counted (l : List Nat) (a b : Mask) (c : ∀e∈l,act e=true → a e=true → b e=false) :
    pairCount l a b + count (term a b) (l.flatMap lossesAt) = (l.map unitCost).sum := by
  induction l with
  | nil => rfl
  | cons e es ih =>
    have tmp:=ih (fun k hk=>c k (by simp [hk]))
    have k:=c e (by simp)
    have cost : (a e).toNat+(b e).toNat + count (term a b) (lossesAt e)=unitCost e := by
      cases he:act e <;> cases ha:a e <;> cases hb:b e <;> simp [he,ha,hb,count,term,lo,hi,gap,val,unitCost,lossesAt] at k ⊢
    rw [List.flatMap_cons,countAppend]
    change ((a e).toNat+(b e).toNat+pairCount es a b)+(count (term a b) (lossesAt e)+count (term a b) (es.flatMap lossesAt)) =
      unitCost e+(es.map unitCost).sum
    omega

private theorem step (f : Term→Bool) (l : List Lit) (i : Nat) (h : i<l.length) :
    count f (l.take (i+1))=count f (l.take i)+(val f (l[i]?.getD (lo 0,false))).toNat := by
  induction l generalizing i with
  | nil => simp at h
  | cons x xs ih =>
    cases i with
    | zero => simp [count]
    | succ j =>
      have z:=ih j (by simpa using h)
      simp only [List.take_succ_cons,List.getElem?_cons_succ,count,List.map_cons,List.sum_cons] at z ⊢;omega

private theorem prefixLe (f : Term→Bool) (l : List Lit) (i : Nat) : count f (l.take i)≤count f l := by
  induction l generalizing i with
  | nil => simp [count]
  | cons x xs ih =>
    cases i with
    | zero => simp [count]
    | succ n => have z:=ih n;simp only [List.take_succ_cons,count,List.map_cons,List.sum_cons] at z ⊢;omega

private theorem ordinary : ∀k : Fin 122, (next k.val).1.1≠3 := by decide +kernel
private theorem lengthLoss : losses.length=122 := by decide +kernel
private theorem cost122 : (ids.map unitCost).sum=122 := by decide +kernel
private theorem nextVal (a b : Mask) (i : Nat) (h : i<losses.length) :
    val (interp a b) (next i)=val (term a b) (next i) := by
  have z:=ordinary ⟨i,by rw [lengthLoss] at h;exact h⟩
  simp [val,interp,z]

/-- The first 6 rules represent genuine squares and definitions of empty active
slots. Rules 6 through 9 are the sparse prefix-counter clauses. -/
def rule (r : Term) : List Lit :=
  let e:=r.2.1;let k:=r.2.2
  match r.1 with
  | 0 => [(lo e,false),(hi e,false)]
  | 1 => [(lo e,true),(hi e,true),(gap e,true)]
  | 2 => [(lo e,false),(gap e,false)]
  | 3 => [(hi e,false),(gap e,false)]
  | 4 => (faces[e]?.getD []).map fun j=>(lo j,false)
  | 5 => (faces[e]?.getD []).map fun j=>(hi j,false)
  | 6 => [flip (next e),(pref (e+1) 1,true)]
  | 7 => [(pref e k,false),(pref (e+1) k,true)]
  | 8 => [flip (next e),(pref e k,false),(pref (e+1) (k+1),true)]
  | _ => [flip (next e),(pref e 15,false)]

def valid (r : Term) := match r.1 with
  | 0 => r.2.1<80 ∧ act r.2.1=true
  | 1 | 2 | 3 => True
  | 4 | 5 => r.2.1<faces.length
  | _ => r.2.1<losses.length
instance (r : Term) : Decidable (valid r) := by unfold valid;split <;> infer_instance

private theorem slotValue (f:Term→Bool) (l:Lit) : val f (flip l) = !val f l := by
  obtain ⟨t,s⟩:=l;cases v:f t <;> cases s <;> simp [flip,val,v]

private theorem rulesTrue (a b : Mask) (fa : Free faces a) (fb : Free faces b)
    (c : ∀e∈ids,act e=true→a e=true→b e=false)
    (big : 107≤pairCount ids a b) (r : Term) (hv : valid r) :
    (rule r).any (val (interp a b)) = true := by
  obtain ⟨t,e,k⟩:=r
  rcases t with _|t
  · obtain ⟨hm,ac⟩:=hv
    have h:=c e (List.mem_range.mpr hm) ac
    cases x:a e <;> cases y:b e <;> simp [rule,val,interp,term,lo,hi,x,y] at h ⊢
  rcases t with _|t
  · cases x:a e <;> cases y:b e <;> simp [rule,val,interp,term,lo,hi,gap,x,y]
  rcases t with _|t
  · cases x:a e <;> cases y:b e <;> simp [rule,val,interp,term,lo,hi,gap,x,y]
  rcases t with _|t
  · cases x:a e <;> cases y:b e <;> simp [rule,val,interp,term,lo,hi,gap,x,y]
  rcases t with _|t
  · have ix:e<faces.length:=hv
    obtain ⟨x,hx,ha⟩:=fa faces[e] (List.getElem_mem ix)
    apply List.any_eq_true.mpr
    refine ⟨(lo x,false),List.mem_map.mpr ⟨x,by simpa [List.getElem?_eq_getElem ix] using hx,rfl⟩,?_⟩
    simp [val,interp,lo,term,ha]
  rcases t with _|t
  · have ix:e<faces.length:=hv
    obtain ⟨x,hx,ha⟩:=fb faces[e] (List.getElem_mem ix)
    apply List.any_eq_true.mpr
    refine ⟨(hi x,false),List.mem_map.mpr ⟨x,by simpa [List.getElem?_eq_getElem ix] using hx,rfl⟩,?_⟩
    simp [val,interp,hi,term,ha]
  have he : e<losses.length:=hv
  have st : num a b (e+1) = num a b e +(val (term a b) (next e)).toNat :=step _ _ _ he
  have limit : num a b (e+1)≤15 := by
    have h:=counted ids a b c; rw [cost122] at h
    have le:=prefixLe (term a b) losses (e+1)
    change num a b (e+1)≤count (term a b) (ids.flatMap lossesAt) at le;omega
  have norm:=nextVal a b e he
  rcases t with _|t
  · simp only [rule,List.any_cons,List.any_nil,Bool.or_false,slotValue,norm]
    change (!val (term a b) (next e) || (decide (1≤num a b (e+1))==true))=true
    cases z:val (term a b) (next e) <;> simp [z] at st ⊢ <;> omega
  rcases t with _|t
  · change ((decide (k≤num a b e)==false) || ((decide (k≤num a b (e+1))==true) || false))=true
    simp;omega
  rcases t with _|t
  · simp only [rule,List.any_cons,List.any_nil,Bool.or_false,slotValue,norm]
    change (!val (term a b) (next e) || ((decide (k≤num a b e)==false) || (decide (k+1≤num a b (e+1))==true)))=true
    cases z:val (term a b) (next e) <;> simp [z] at st ⊢ <;> omega
  · simp only [rule,List.any_cons,List.any_nil,Bool.or_false,slotValue,norm]
    change (!val (term a b) (next e) || (decide (15≤num a b e)==false))=true
    cases z:val (term a b) (next e) <;> simp [z] at st ⊢ <;> omega

private def triples (s : String) : List Term := (Fixed63.Mask107.parseRows s).map fun row=>
  match row with
  | [t,e,k] => (t.toNat,e.toNat,k.toNat)
  | _ => (10,0,0)
def tags := triples (include_str "vars.txt")
def rules := triples (include_str "rules.txt")
def lookup (n : Nat) : Term := tags[n-1]?.getD (lo 0)
def decode (z : Int) : Lit := (lookup z.natAbs,decide (0<z))

/-- The actual signed DIMACS clauses checked by LRAT, decoded through the listed
variable meanings, coincide in order with the semantic square and counter clauses. -/
private theorem content : Fixed63.Mask107.full.map (List.map decode) = rules.map rule := by native_decide
private theorem safe : rules.all (fun r=>decide (valid r)) = true := by native_decide

/-- An actual physical graph with at least 107 horizontal edges would extend
to an assignment to every one of the 1,803 variables in the archived CNF. -/
theorem graphToFormula (a b : Mask)
    (free : ∀f∈gluedFaces ids faces ends,∃s∈f,selected a b hole s=false)
    (large : 107≤pairCount ids a b) :
    Fixed63.Mask107.Sat (fun n=>interp a b (lookup n)) Fixed63.Mask107.full := by
  obtain ⟨fa,fb,hc⟩:=(physical ids faces ends a b hole).mp free
  intro cl hcl
  have present : cl.map decode ∈ Fixed63.Mask107.full.map (List.map decode) :=
    List.mem_map.mpr ⟨cl,hcl,rfl⟩
  rw [content] at present
  obtain ⟨r,hr,eqn⟩:=List.mem_map.mp present
  have isValid : valid r := by simpa using (List.all_eq_true.mp safe r hr)
  have check:=rulesTrue a b fa fb hc large r isValid
  rw [eqn] at check
  obtain ⟨lit,hl,hit⟩:=List.any_eq_true.mp check
  obtain ⟨z,hz,rfl⟩:=List.mem_map.mp hl
  exact ⟨z,hz,beq_iff_eq.mp hit⟩

/-- All copies of Q5 with exactly the crossing holes encoded by 18575904 and
no coordinate square have at most 106 edges in their two horizontal layers. -/
theorem max106 (a b : Mask)
    (free : ∀f∈gluedFaces ids faces ends,∃s∈f,selected a b hole s=false) :
    pairCount ids a b≤106 := by
  by_cases h : 107≤pairCount ids a b
  · exact False.elim (Fixed63.Mask107.full_unsat _ (graphToFormula a b free h))
  · omega

#print axioms graphToFormula
#print axioms max106

def lowerWitness : Mask := fun i=>(575449528643266996328350:Nat).testBit i
def upperWitness : Mask := fun i=>(1157566327613710526070517:Nat).testBit i

/-- The matching 55+51-edge optimum. All 240 coordinate squares in Q6
are checked directly on the same physical edge encoding. -/
theorem attain106 : (∀f∈gluedFaces ids faces ends,∃s∈f,selected lowerWitness upperWitness hole s=false)
    ∧ pairCount ids lowerWitness upperWitness=106 := by decide +kernel

theorem sharp106 :
    (∃a b, (∀f∈gluedFaces ids faces ends,∃s∈f,selected a b hole s=false) ∧ pairCount ids a b=106) ∧
    (∀a b, (∀f∈gluedFaces ids faces ends,∃s∈f,selected a b hole s=false) → pairCount ids a b≤106) :=
  ⟨⟨lowerWitness,upperWitness,attain106⟩,max106⟩

#print axioms sharp106
end MaskBridge63

