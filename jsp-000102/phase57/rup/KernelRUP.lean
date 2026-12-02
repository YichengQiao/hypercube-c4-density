import Std
/-! Kernel-reducible ordered reverse unit propagation, independent of the compiled LRAT checker.
    The variable named in a DIMACS literal keeps its positive number. -/
namespace KernelRUP57
abbrev Clause := List Int
abbrev Formula := List Clause
def Value (v : Nat→Bool) (l : Int) := (v l.natAbs == decide (0<l))
def Holds (v : Nat→Bool) (c : Clause) := ∃l∈c,Value v l=true
def Satisfies (v : Nat→Bool) (f : Formula) := ∀c∈f,Holds v c

-- Separate codes for the two signs of a physical DIMACS variable.
def code : Int→Nat | .ofNat n => 2*n | .negSucc n => 2*n+1
theorem code_inj : ∀a b:Int, code a=code b → a=b := by
  intro a b h
  cases a <;> cases b <;> simp [code] at * <;> omega
def put (s : Nat) (l : Int) := s ||| (1 <<< code l)
def Sound (v : Nat→Bool) (s : Nat) := ∀l:Int,s.testBit (code l)=true → Value v l=false
theorem put_sound (v) (s) (l) (h : Sound v s) (fal : Value v l=false) : Sound v (put s l) := by
  intro k hk
  simp only [put,Nat.testBit_or,Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq] at hk
  rcases hk with hk | hk
  · exact h k hk
  · exact (code_inj _ _ hk) ▸ fal

def start : Clause→Nat | []=>0 | l::ls=>put (start ls) l
theorem init_sound (v) (c) (h : ¬Holds v c) : Sound v (start c) := by
  induction c with
  | nil => intro l hl; simp [start] at hl
  | cons a c ih =>
    apply put_sound
    · apply ih
      rintro ⟨q,hq,vq⟩;exact h ⟨q,by simp [hq],vq⟩
    · cases z:Value v a
      · rfl
      · exact False.elim (h ⟨a,by simp,z⟩)

theorem opposite (v) (l:Int) (hn:l≠0) : Value v (-l) = !(Value v l) := by
  by_cases hp : 0<l
  · have hneg : ¬0< -l := by omega
    simp [Value,Int.natAbs_neg,hp,hneg]
  · have hneg : 0< -l := by omega
    simp [Value,Int.natAbs_neg,hp,hneg]

def run (s : Nat) : List Clause→Bool
  | []=>false
  | c::cs =>
    match c.filter (fun l => !(s.testBit (code l))) with
    | []=>true
    | [a]=> if a=0 then false else run (put s (-a)) cs
    | _=>false

theorem conflict (v) (cs : List Clause) (s) (known : Sound v s)
    (all : ∀c∈cs,Holds v c) : run s cs = true → False := by
  induction cs generalizing s with
  | nil => simp [run]
  | cons c cs ih =>
    intro chk
    obtain ⟨z,hz,vz⟩:=all c (by simp)
    have must : z∈c.filter (fun l => !(s.testBit (code l))) := by
      apply List.mem_filter.mpr
      refine ⟨hz,?_⟩
      cases ev:s.testBit (code z)
      · rfl
      · have no:=known z ev
        simp_all
    simp only [run] at chk
    split at chk
    · rename_i eq;rw [eq] at must;simp at must
    · rename_i a eq;rw [eq] at must
      obtain rfl := List.mem_singleton.mp must
      split at chk
      · contradiction
      · rename_i nz
        have negated : Value v (-z)=false := by rw [opposite v z nz,vz];rfl
        exact ih _ (put_sound v _ _ known negated) (fun q hq => all q (by simp [hq])) chk
    · contradiction

theorem entail (target : Clause) (hints : List Clause) (check : run (start target) hints=true)
    (v : Nat→Bool) (models : Satisfies v hints) : Holds v target := by
  apply Classical.byContradiction
  intro h
  exact conflict v hints _ (init_sound v target h) models check

/-- The first actual RUP addition, original statement 40,666, using initial clauses 675 and 521. -/
def firstTarget : Clause := [-1036,-1028,-1089]
def firstParents : List Clause := [[-1025,-1028,-1036,-1089],[1025,-1028,-1036,-1089]]
theorem first_checked : run (start firstTarget) firstParents=true := by decide +kernel
theorem first_entails (v) (p:Satisfies v firstParents) : Holds v firstTarget :=
  entail firstTarget firstParents first_checked v p

/-- Removing the second hint removes the conflict. -/
theorem incomplete : run (start firstTarget) firstParents.tail=false := by decide +kernel
#print axioms entail
#print axioms first_entails
#print axioms incomplete
end KernelRUP57

