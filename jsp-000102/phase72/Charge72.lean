import Std

namespace Charge72

abbrev Mask := Nat → Bool
def weight (l : List Nat) (v : Mask) := (l.map fun x => (v x).toNat).sum
def lose (v m : Mask) : Mask := fun x => m x && !(v x)
def both (v m : Mask) : Mask := fun x => v x && m x
def inter (h m n p : Mask) : Mask := both (both (both h m) n) p

private theorem perm {l r : List Nat} (hp : l.Perm r) (v : Mask) :
    weight l v = weight r v := by
  induction hp with
  | nil => rfl
  | cons x _ ih => exact congrArg (fun n => (v x).toNat + n) ih
  | swap x y l =>
    change (v y).toNat + ((v x).toNat + weight l v) =
      (v x).toNat + ((v y).toNat + weight l v)
    omega
  | trans _ _ h k => exact h.trans k

private theorem append (l r : List Nat) (v : Mask) :
    weight (l++r) v = weight l v + weight r v := by
  induction l with
  | nil => simp [weight]
  | cons x l h =>
    change (v x).toNat + weight (l++r) v = (v x).toNat + weight l v + weight r v
    omega

def ends (edges : List (Nat × Nat)) := edges.flatMap fun a => [a.1,a.2]
def independent (edges : List (Nat × Nat)) (v : Mask) :=
  ∀ a ∈ edges, !(v a.1 && v a.2) = true

private theorem covered (l : List (Nat × Nat)) (v : Mask) (ok : independent l v) :
    weight (ends l) v ≤ l.length := by
  induction l with
  | nil => simp [weight,ends]
  | cons a l ih =>
    have h := ok a (by simp)
    have p := ih (fun e m => ok e (by simp [m]))
    have w : (v a.1).toNat + (v a.2).toNat ≤ 1 := by
      cases x:v a.1 <;> cases y:v a.2 <;> simp_all
    change (v a.1).toNat + ((v a.2).toNat + weight (ends l) v) ≤ l.length+1
    omega

private theorem unpaired (l : List Nat) (v m : Mask) :
    weight l v + weight l (lose v m) ≤ l.length := by
  induction l with
  | nil => simp [weight]
  | cons a l ih =>
    have w : (v a).toNat + (lose v m a).toNat ≤ 1 := by
      unfold lose
      cases v a <;> cases m a <;> decide
    change (v a).toNat + weight l v + ((lose v m a).toNat + weight l (lose v m)) ≤ l.length+1
    omega

private theorem empty (l : List Nat) (v : Mask) (h : ∀ x∈l,v x=false) : weight l v=0 := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    change (v a).toNat + weight l v=0
    rw [h a (by simp),ih (fun x m => h x (by simp [m]))]
    rfl

/-- A matching, a list of available unmatched sites, and the sites banned so far. -/
structure Partition (sites : List Nat) where
  matching : List (Nat × Nat)
  free : List Nat
  banned : List Nat
  permutes : (ends matching ++ free ++ banned).Perm sites

def Partition.bound (P : Partition sites) := P.matching.length + P.free.length
def Partition.accepts (P : Partition sites) (v : Mask) :=
  independent P.matching v ∧ ∀ x∈P.banned, v x=false

/-- Marked sites must either be unmatched or already known to be included. -/
def Partition.marks (P : Partition sites) (v m : Mask) :=
  ∀ x∈ends P.matching ++ P.banned, m x=true → v x=true

theorem charge (sites : List Nat) (P : Partition sites) (v m : Mask)
    (ok : P.accepts v) (marks : P.marks v m) :
    weight sites v + weight sites (lose v m) ≤ P.bound := by
  have loss := empty (ends P.matching ++ P.banned) (lose v m) (by
    intro x h
    unfold lose
    cases eq:m x
    · simp
    · simp [marks x h eq])
  rw [append] at loss
  rw [←perm P.permutes v,←perm P.permutes (lose v m)]
  simp only [append,Partition.bound]
  have a := covered P.matching v ok.1
  have b := unpaired P.free v m
  have c := empty P.banned v ok.2
  omega

theorem exposed (sites : List Nat) (P : Partition sites) (v : Mask)
    (ok : P.accepts v) (tight : P.bound ≤ weight sites v) (x : Nat) (h : x∈P.free) :
    v x = true := by
  have a := covered P.matching v ok.1
  have c := empty P.banned v ok.2
  rw [←perm P.permutes v,append,append] at tight
  unfold Partition.bound at tight
  have full : P.free.length ≤ weight P.free v := by omega
  suffices ∀ (l : List Nat), x∈l → l.length ≤ weight l v → v x=true from this _ h full
  intro l
  induction l with
  | nil => simp
  | cons y l ih =>
    intro hx bound
    change l.length+1 ≤ (v y).toNat + weight l v at bound
    have ceiling := unpaired l v v
    cases val:v y
    · simp [val] at bound
      omega
    · rcases List.mem_cons.mp hx with eq | mem
      · rw [eq,val]
      · simp [val] at bound
        exact ih mem (by omega)

def compatible (l : List Nat) (h x y z : Mask) :=
  ∀ a∈l, inter h x y z a=false

private theorem conflictBit (h x y z m n p : Bool) (v : (h && x && y && z)=false) :
    (h && m && n && p).toNat ≤ (m && !x).toNat + (n && !y).toNat + (p && !z).toNat := by
  decide +revert +kernel

theorem conflict (l : List Nat) (h x y z m n p : Mask) (ok : compatible l h x y z) :
    weight l (inter h m n p) ≤ weight l (lose x m) + weight l (lose y n) + weight l (lose z p) := by
  induction l with
  | nil => simp [weight]
  | cons a l ih =>
    have v := ih (fun b hb => ok b (by simp [hb]))
    have w := conflictBit (h a) (x a) (y a) (z a) (m a) (n a) (p a) (ok a (by simp))
    change (inter h m n p a).toNat ≤ (lose x m a).toNat + (lose y n a).toNat + (lose z p a).toNat at w
    change (inter h m n p a).toNat + weight l (inter h m n p) ≤
      (lose x m a).toNat + weight l (lose x m) + ((lose y n a).toNat + weight l (lose y n)) +
      ((lose z p a).toNat + weight l (lose z p))
    omega

theorem joint (l : List Nat) (h x y z m n p : Mask) (u v w : Partition l)
    (ok : compatible l h x y z) (a : u.accepts x) (b : v.accepts y) (c : w.accepts z)
    (ma : u.marks x m) (mb : v.marks y n) (mc : w.marks z p)
    (joins : 85 ≤ weight l x + weight l y) (opposite : 36 ≤ weight l z) :
    121 + weight l (inter h m n p) ≤ u.bound + v.bound + w.bound := by
  have := conflict l h x y z m n p ok
  have := charge l u x m a ma
  have := charge l v y n b mb
  have := charge l w z p c mc
  omega

#print axioms charge
#print axioms exposed
#print axioms joint
end Charge72
