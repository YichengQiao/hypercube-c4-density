import Wired70
namespace Slots70
open Charges70 Arms70
set_option maxRecDepth 20000
set_option maxHeartbeats 2400000

inductive Slot where
  | one (x : EdgeBit)
  | edge (a b u v : EdgeBit) (extra : List Pattern)
  | join (u v c : EdgeBit) (armHole : Bool)

def squares : Slot → List Pattern
  | .one _ => []
  | .edge a b u v more => [u,v,opposed a,opposed b] :: more
  | .join u v c h => if h then [] else [[u,v,opposed c]]

def blocked (q : Nat) : Slot → List Pattern
  | .edge a b u v more =>
    let c := opposed u
    let e := opposed v
    [u,v,opposed a,opposed b] ::
      ((if q=0 then pair4 a b c e else [[a,b,c,e]]) ++ more)
  | s => squares s

def units (q : Nat) : Slot → List Event
  | .one x => [single x]
  | .edge a b u v _ =>
    if q=0 then [] else [pair4 a b (opposed u) (opposed v),triple4 a b (opposed u) (opposed v)]
  | .join u v c h =>
    let a := opposed u
    let b := opposed v
    if h then [single a,single b,single c] else [[[a,b],[a,c],[b,c]],[[a,b,c]]]

def active (m : Bits) (v : EdgeBit) := (sees m v).toNat
def space (m : Bits) : Slot → Nat
  | .one x => active m x
  | .edge a b _ _ _ => 1 + active m a + active m b
  | .join _ _ c h => 1 + h.toNat + active m c
def used (m : Bits) : Slot → Nat
  | .one _ => 0
  | .edge _ _ u v _ | .join u v _ _ => active m u + active m v

def clean (m : Bits) (ps : List Pattern) := ps.all fun p => !(p.all (sees m))
def small (q : Nat) : Slot → Bool
  | .edge .. => q == 0 || q == 2
  | _ => true

private theorem flip (m : Bits) (x : EdgeBit) :
    sees m (opposed x) = !sees m x := by
  rcases x with ⟨n,b⟩
  cases e:m n <;> cases b <;> simp [sees,opposed,e]

private theorem fits (m : Bits) (s : Slot) (c : clean m (squares s)=true) :
    used m s ≤ space m s := by
  cases s with
  | one x => simp [used]
  | edge a b u v more =>
    cases h1:sees m a <;> cases h2:sees m b <;>
    cases h3:sees m u <;> cases h4:sees m v <;>
    simp [clean,squares,space,used,active,flip,h1,h2,h3,h4] at c ⊢
  | join u v x h =>
    cases h <;> cases h1:sees m x <;> cases h2:sees m u <;> cases h3:sees m v <;>
    simp [clean,squares,space,used,active,flip,h1,h2,h3] at c ⊢

theorem tally (m : Bits) (s : Slot) (q : Nat) (size : small q s=true)
    (c : clean m (squares s)=true) (lim : space m s ≤ used m s + q) :
    clean m (blocked q s)=true ∧ count m (units q s) + used m s = space m s := by
  cases s with
  | one x => simp [units,single,space,used,blocked,squares,active,clean,count,holds]
  | join u v x h =>
    refine ⟨c,?_⟩
    cases h <;> cases h1:sees m x <;> cases h2:sees m u <;> cases h3:sees m v <;>
    simp [clean,squares,space,used,active,units,single,count,holds,flip,h1,h2,h3] at c ⊢
  | edge a b u v more =>
    simp [small] at size
    rcases size with rfl | rfl <;>
    cases h1:sees m a <;> cases h2:sees m b <;>
    cases h3:sees m u <;> cases h4:sees m v <;>
    simp [space,used,active,h1,h2,h3,h4] at lim <;>
    simp [clean,squares,flip,h1,h2,h3,h4] at c <;>
    simp [blocked,clean,space,used,active,units,pair4,triple4,count,holds,flip,h1,h2,h3,h4] <;> exact c

def sum (f : Slot → Nat) (ss : List Slot) := (ss.map f).sum

private theorem enough (m : Bits) (ss : List Slot)
    (good : ∀ s∈ss, clean m (squares s)=true) : sum (used m) ss ≤ sum (space m) ss := by
  induction ss with
  | nil => simp [sum]
  | cons s l ih =>
    have h := fits m s (good s (by simp))
    have e := ih (fun x hx => good x (by simp [hx]))
    simp only [sum,List.map_cons,List.sum_cons] at e ⊢
    omega

private theorem addCount (m : Bits) (xs ys : List Event) :
    count m (xs++ys) = count m xs + count m ys := by
  induction xs with
  | nil => simp [count]
  | cons z zs ih =>
    simp only [count,List.cons_append,List.map_cons,List.sum_cons] at ih ⊢
    omega

theorem accounted (m : Bits) (ss : List Slot) (q : Nat)
    (good : ∀ s∈ss, clean m (squares s)=true) (ok : ss.all (small q)=true)
    (cap : sum (space m) ss ≤ sum (used m) ss + q) :
    clean m (ss.flatMap (blocked q))=true ∧
      count m (ss.flatMap (units q)) + sum (used m) ss = sum (space m) ss := by
  induction ss with
  | nil => simp [clean,count,sum]
  | cons s l ih =>
    have c := good s (by simp)
    have tail : ∀x∈l,clean m (squares x)=true := fun x hx => good x (by simp [hx])
    have h := fits m s c
    have y := enough m l tail
    change space m s + sum (space m) l ≤ used m s + sum (used m) l + q at cap
    simp only [List.all_cons,Bool.and_eq_true] at ok
    obtain ⟨a,b⟩ := tally m s q ok.1 c (by omega)
    obtain ⟨f,g⟩ := ih tail ok.2 (by omega)
    constructor
    · simp only [List.flatMap_cons,clean,List.all_append,Bool.and_eq_true]
      exact ⟨a,f⟩
    · simp only [List.flatMap_cons,addCount,
          sum,List.map_cons,List.sum_cons] at b g ⊢
      omega
end Slots70
