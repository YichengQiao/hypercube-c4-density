import Std

namespace Farkas62

abbrev Term := Nat × Int

structure Row where
  terms : List Term
  rhs : Int
  weight : Nat
  deriving Repr, DecidableEq, Inhabited

structure Group where
  var : Nat
  lo : Int
  hi : Int
  cs : List Int
  deriving Repr, DecidableEq, Inhabited

def dot (x : Nat→Int) (terms : List Term) : Int :=
  (terms.map (fun t=>t.2*x t.1)).sum

def rowValue (x : Nat→Int) (r : Row) := dot x r.terms

def Feasible (rows : List Row) (groups : List Group) (x : Nat→Int) : Prop :=
  (∀r∈rows,rowValue x r≤r.rhs) ∧ (∀g∈groups,g.lo≤x g.var ∧ x g.var≤g.hi)

def scaled (w : Int) (terms : List Term) : List Term :=
  terms.map (fun t=>(t.1,w*t.2))
def rowTerms (rows : List Row) : List Term := rows.flatMap (fun r=>scaled r.weight r.terms)
def groupTerms (groups : List Group) : List Term :=
  groups.flatMap (fun g=>g.cs.map (fun c=>(g.var,c)))

def cmp (s t : Term) : Bool := decide (s.1<t.1 ∨ (s.1=t.1 ∧ s.2≤t.2))
def sorted (ts : List Term) := (ts.filter (fun t=>decide (t.2≠0))).mergeSort cmp

def rowBound (rows : List Row) : Int := (rows.map (fun r=>(r.weight:Int)*r.rhs)).sum
def floorTerm (g : Group) : Int := min (g.lo*g.cs.sum) (g.hi*g.cs.sum)
def groupBound (groups : List Group) : Int := (groups.map floorTerm).sum

/-- Check the complete multiset of nonzero weighted contributions, then compare
    the box minimum against the weighted right-hand-side total. -/
def check (rows : List Row) (groups : List Group) : Bool :=
  (sorted (rowTerms rows) == sorted (groupTerms groups)) &&
    decide (rowBound rows<groupBound groups)

private theorem dotCons (x : Nat→Int) (t : Term) (ts : List Term) :
    dot x (t::ts)=t.2*x t.1+dot x ts := rfl

private theorem appendDot (x : Nat→Int) (l m : List Term) : dot x (l++m)=dot x l+dot x m := by
  induction l with
  | nil => simp [dot]
  | cons a l ih => simp only [List.cons_append,dotCons,ih];omega

private theorem permDot (x : Nat→Int) {l m : List Term} (h : l.Perm m) : dot x l=dot x m := by
  induction h with
  | nil => rfl
  | cons t _ ih => simp only [dotCons];omega
  | swap s t l => simp only [dotCons];omega
  | trans _ _ p q => exact p.trans q

private theorem filterDot (x : Nat→Int) (ts : List Term) :
    dot x (ts.filter (fun t=>decide (t.2≠0)))=dot x ts := by
  induction ts with
  | nil => rfl
  | cons s ts ih =>
    by_cases h : s.2=0 <;> simp [List.filter_cons,h,dotCons] at ih ⊢ <;> exact ih

private theorem sortedDot (x : Nat→Int) (ts : List Term) : dot x (sorted ts)=dot x ts := by
  exact (permDot x (List.mergeSort_perm _ cmp)).trans (filterDot x ts)

private theorem scaledDot (x : Nat→Int) (w : Int) (ts : List Term) :
    dot x (scaled w ts)=w*dot x ts := by
  induction ts with
  | nil => simp [scaled,dot]
  | cons t ts ih =>
    change (w*t.2)*x t.1+dot x (scaled w ts)=w*(t.2*x t.1+dot x ts)
    rw [ih,Int.mul_assoc,Int.mul_add]

private theorem rowsLe (rows : List Row) (x : Nat→Int) (h : ∀r∈rows,rowValue x r≤r.rhs) :
    dot x (rowTerms rows)≤rowBound rows := by
  induction rows with
  | nil => exact Int.le_refl 0
  | cons r rs ih =>
    have tail:=ih (fun z hz=>h z (by simp [hz]))
    have head:=Int.mul_le_mul_of_nonneg_left (h r (by simp)) (Int.ofNat_zero_le r.weight)
    change dot x (scaled r.weight r.terms ++ rowTerms rs)≤(r.weight:Int)*r.rhs+rowBound rs
    rw [appendDot,scaledDot]
    change (r.weight:Int)*dot x r.terms≤_ at head
    omega

private theorem columnDot (x : Nat→Int) (i : Nat) (cs : List Int) :
    dot x (cs.map (fun c=>(i,c)))=cs.sum*x i := by
  induction cs with
  | nil => simp [dot]
  | cons c cs ih =>
    change c*x i+dot x (cs.map (fun d=>(i,d)))=(c+cs.sum)*x i
    rw [ih,Int.add_mul]

private theorem floorLe (g : Group) (x : Nat→Int) (bounds : g.lo≤x g.var ∧ x g.var≤g.hi) :
    floorTerm g≤g.cs.sum*x g.var := by
  rw [Int.mul_comm g.cs.sum (x g.var)]
  by_cases sign : 0≤g.cs.sum
  · exact Int.le_trans (Int.min_le_left _ _) (Int.mul_le_mul_of_nonneg_right bounds.1 sign)
  · exact Int.le_trans (Int.min_le_right _ _) (Int.mul_le_mul_of_nonpos_right bounds.2 (by omega))

private theorem groupsGe (gs : List Group) (x : Nat→Int) (b : ∀g∈gs,g.lo≤x g.var ∧ x g.var≤g.hi) :
    groupBound gs≤dot x (groupTerms gs) := by
  induction gs with
  | nil => exact Int.le_refl 0
  | cons g gs ih =>
    have head:=floorLe g x (b g (by simp))
    have tail:=ih (fun z hz=>b z (by simp [hz]))
    change floorTerm g+groupBound gs≤dot x ((g.cs.map (fun c=>(g.var,c)))++groupTerms gs)
    rw [appendDot,columnDot]
    omega

/-- An accepted sparse certificate refutes every integer assignment to all
    original rows and the stated component bounds. -/
theorem refute (rows : List Row) (groups : List Group) (h : check rows groups=true)
    (x : Nat→Int) : ¬ Feasible rows groups x := by
  intro feasible
  obtain ⟨sortedEq,strict⟩:=Bool.and_eq_true_iff.mp h
  have he : sorted (rowTerms rows)=sorted (groupTerms groups) := beq_iff_eq.mp sortedEq
  have lt : rowBound rows<groupBound groups := of_decide_eq_true strict
  have val:=congrArg (dot x) he
  rw [sortedDot,sortedDot] at val
  have upper:=rowsLe rows x feasible.1
  have lower:=groupsGe groups x feasible.2
  omega

#print axioms refute
end Farkas62
