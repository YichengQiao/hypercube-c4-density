import Unique59

namespace Tournament60

open Triangle59 DenseTriangle59

abbrev Code := Nat × Nat × Nat

def states : List Code := (List.range 4).flatMap fun x =>
  (List.range (4-x)).flatMap fun y => (List.range (4-x-y)).map fun z => (x,y,z)

theorem twenty : states.length = 20 ∧ states.Nodup := by decide

theorem valid (x y z : Nat) : (x,y,z) ∈ states ↔ x+y+z≤3 := by
  simp only [states,List.mem_flatMap,List.mem_range,List.mem_map,Prod.mk.injEq]
  constructor
  · rintro ⟨a,ha,b,hb,c,hc,rfl,rfl,rfl⟩
    omega
  · intro h
    exact ⟨x,by omega,y,by omega,z,by omega,rfl,rfl,rfl⟩

/-- Starting at the marked corner, read the dense, same-row, same-column and opposite cells. -/
def realizes (q : Bool → Bool → Nat) (a b : Bool) (c : Code) : Prop :=
  q a b=129+c.1+c.2.1+c.2.2 ∧ q a (!b)=128-c.1 ∧
  q (!a) b=128-c.2.1 ∧ q (!a) (!b)=128-c.2.2

private theorem flip_ne : ∀ b : Bool,(!b) ≠ b := by decide

private theorem reorder (q : Bool → Bool → Nat) (a b : Bool)
    (h : q false false+q false true+q true false+q true true=513) :
    q a b+q a (!b)+q (!a) b+q (!a) (!b)=513 := by
  cases a <;> cases b <;> simp only [Bool.not_true, Bool.not_false] <;> omega

theorem physicalTables (g : Nat→Bool) (he : Dense59.count Dense59.edges g=683)
    (light : ∀ i : V,Dense59.count Dense59.edges (Dense59.axis g i.val)=85)
    (small : ∀v : Nat,v<128 → total pairs (denseAt g v)≤6)
    (cap : ∀p∈pairs,∀a b,sqSize g p.1 p.2 a b≤132)
    (i j : V) (ij : i<j) :
    ∃ c∈states, realizes (sqSize g i j) (canonical g i j) (canonical g j i) c := by
  let q := sqSize g i j
  let a := canonical g i j
  let b := canonical g j i
  have mem := (allPairs.2 i j).mpr ij
  have h := Unique59.uniqueOfCap g (canonical g) (canonicalGood g he light) small (i,j) mem
  change ∀x y,129≤q x y ↔ x=a ∧ y=b at h
  have h1 : q a (!b)≤128 := by
    have nh : ¬129≤q a (!b) := fun k => flip_ne b ((h a (!b)).mp k).2
    omega
  have h2 : q (!a) b≤128 := by
    have nh : ¬129≤q (!a) b := fun k => flip_ne a ((h (!a) b).mp k).1
    omega
  have h3 : q (!a) (!b)≤128 := by
    have nh : ¬129≤q (!a) (!b) := fun k => flip_ne a ((h (!a) (!b)).mp k).1
    omega
  have bound : q a b≤132 := cap (i,j) mem a b
  have s := reorder q a b (Dense59.denseQuadrant g i.val j.val (Nat.ne_of_lt ij) he (light i) (light j)).1
  refine ⟨(128-q a (!b),128-q (!a) b,128-q (!a) (!b)), (valid _ _ _).mpr (by omega), ?_⟩
  change q a b=_ ∧ q a (!b)=_ ∧ q (!a) b=_ ∧ q (!a) (!b)=_
  dsimp only
  omega

theorem codeUnique (q : Bool→Bool→Nat) (a b : Bool) (c d : Code)
    (vc : c∈states) (vd : d∈states) (hc : realizes q a b c) (hd : realizes q a b d) : c=d := by
  obtain ⟨x,y,z⟩:=c
  obtain ⟨u,v,w⟩:=d
  have c0 := (valid x y z).mp vc
  have d0 := (valid u v w).mp vd
  simp only [realizes] at hc hd
  have : x=u := by omega
  have : y=v := by omega
  have : z=w := by omega
  simp_all

theorem cellBounds (q : Bool→Bool→Nat) (a b : Bool) (c : Code) (hc : c∈states)
    (hr : realizes q a b c) : ∀x y,125≤q x y ∧ q x y≤132 := by
  obtain ⟨u,v,w⟩:=c
  have h := (valid u v w).mp hc
  simp only [realizes] at hr
  intro x y
  cases a <;> cases b <;> cases x <;> cases y <;>
    simp only [Bool.not_true,Bool.not_false] at hr <;> omega

/-- In a light-normal seven-face the three marked rows and three unmarked rows
    have sums at most 257+(m-129) and 256 respectively. The other two cells
    have at most 132 edges each. Their total counts each of the seven-face edges six times. -/
theorem facetUpper (e m : Nat) (h : 6*e ≤ 3*(128+m)+3*256+2*132) :
    (m≤129 → e≤300) ∧ (m≤130 → e≤301) ∧ (m≤131 → e≤301) ∧ (m≤132 → e≤302) := by omega

/-- With all dense cells equal to 129, the six light row sums add to
    3*257+3*256=1539. Each heavy edge occurs six times and each light edge five times. -/
theorem at129 (e opposite h : Nat) (split : e+opposite=598) (tot : 5*e+h=1539)
    (cap : e≤300) (oppCap : opposite≤300) :
    (e=298 ∧ h=49) ∨ (e=299 ∧ h=44) ∨ (e=300 ∧ h=39) := by omega

#print axioms twenty
#print axioms physicalTables
#print axioms codeUnique
#print axioms cellBounds
#print axioms facetUpper
#print axioms at129

end Tournament60
