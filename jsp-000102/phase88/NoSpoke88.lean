import Budget88

namespace NoSpoke88
open Ring88 Budget88 Core75
set_option maxHeartbeats 500000

/-- Address of the ordinary j-spoke at the tip over x (false) or y (true). -/
def tip (t : K) (j : J) (side : Bool) :=
  8 * (2^(5+t.val) + side.toNat) + j.val + 1

/-- Data of the old graph on the t-column of the radial board.
The first two equations express oddness with the selected central and
ordinary spokes. Each tip has a j-spoke since its degree is at least 5. -/
structure Column (m : Board) (t : K) where
  H : Nat → Bool
  square : H (exterior t 0) = xor (H (exterior t 1)) (H (exterior t 2))
  left : ∀ j, H (tip t j false) = xor (H (exterior t 1)) (H (path j t 1))
  right : ∀ j, H (tip t j true) = xor (H (exterior t 2)) (H (path j t 2))
  occupied : ∀ j, H (path j t 1) = true ∨ H (path j t 2) = true
  marked : ∀ j q, m j t = some q → H (path j t 1) = true ∧ H (path j t 2) = true
  hasTip : ∀ s, ∃ j, H (tip t j s) = true

variable {m : Board} {t : K}

def pivot (c : Column m t) : Bool := c.H (exterior t 1) || c.H (exterior t 2)

/-- Three old edges of the square through the prospective extra and row j.
For a lateral one old center j-spoke is present by assumption. -/
def block (c : Column m t) (q : K) (j : J) : Bool :=
  c.H (path j t q) &&
    (if q = 0 then c.H (tip t j false) && c.H (tip t j true)
     else if q = 1 then c.H (tip t j false) else c.H (tip t j true))

def number (c : Column m t) (q : K) := total rows (fun j => (block c q j).toNat)

/-- Every original blocker must receive a deletion. The only possible
peripheral deletion is its row translate. The count premise allows the
central square once when a center spoke is selected. -/
structure Extra (c : Column m t) (q : K) : Prop where
  missing : c.H (exterior t q) = false
  pay : ∀ j, block c q j = true → m j t = some q
  lower : (if pivot c then 3 else 4) ≤ (pivot c).toNat + number c q

private theorem opp (a b : Bool) (occ : a = true ∨ b = true)
    (tipYes : xor true a = true) : a = false ∧ b = true := by
  cases a <;> cases b <;> simp_all

theorem lateralLeft (c : Column m t) (h : Extra c 1) :
    c.H (exterior t 2) = false := by
  cases e : c.H (exterior t 2)
  · rfl
  · obtain ⟨j,w⟩ := c.hasTip true
    rw [c.right j,e] at w
    obtain ⟨a,b⟩ := opp _ _ (c.occupied j).symm w
    have v : block c 1 j = true := by simp [block,c.left j,h.missing,b]
    have no := (c.marked j 1 (h.pay j v)).2
    rw [a] at no
    contradiction

theorem lateralRight (c : Column m t) (h : Extra c 2) :
    c.H (exterior t 1) = false := by
  cases e : c.H (exterior t 1)
  · rfl
  · obtain ⟨j,w⟩ := c.hasTip false
    rw [c.left j,e] at w
    obtain ⟨a,b⟩ := opp _ _ (c.occupied j) w
    have v : block c 2 j = true := by simp [block,c.right j,h.missing,b]
    have no := (c.marked j 2 (h.pay j v)).1
    rw [a] at no
    contradiction

theorem parallel (c : Column m t) (h : Extra c 0) : pivot c = false := by
  have sq := c.square
  rw [h.missing] at sq
  cases a : c.H (exterior t 1) <;> cases b : c.H (exterior t 2)
  · simp [pivot,a,b]
  · simp [a,b] at sq
  · simp [a,b] at sq
  · have z (j : J) : block c 0 j = false := by
      rcases c.occupied j with l | r
      · simp [block,c.left j,l,a]
      · simp [block,c.right j,r,b]
    have g := h.lower
    simp [pivot,number,z,a,b,Core75.const] at g

theorem noSpoke (c : Column m t) (q : K) (h : Extra c q) : pivot c = false := by
  have cases₃ : ∀ z : K,z=0 ∨ z=1 ∨ z=2 := by decide +kernel
  rcases cases₃ q with rfl | rfl | rfl
  · exact parallel c h
  · simp [pivot,h.missing,lateralLeft c h]
  · simp [pivot,h.missing,lateralRight c h]

private theorem cover (xs : List α) (f : α → Nat) (x : α) (h : x ∈ xs) :
    f x ≤ total xs f := by
  induction xs with
  | nil => simp at h
  | cons a xs ih =>
    change f x ≤ f a + total xs f
    rcases List.mem_cons.mp h with rfl | z
    · omega
    · have k := ih z
      omega

theorem four (m : Board) (t q : K) (c : Column m t) (h : Extra c q) :
    4 ≤ price m (exterior t q) := by
  have g := h.lower
  rw [noSpoke c q h] at g
  have a : 4 ≤ number c q := by simpa using g
  have cell : ∀ j : J,∀ u v : K,co (exterior u v) (path j u v) = true := by decide +kernel
  have mem : ∀ u : K,u ∈ ts := by decide +kernel
  apply Nat.le_trans a
  apply totalLe
  intro j _
  let f := fun r => (hit m (exterior t q) j r).toNat
  have ub := cover ts f t (mem t)
  change (block c q j).toNat ≤ total ts f
  cases v : block c q j
  · exact Nat.zero_le _
  · have p : f t = 1 := by simp [f,hit,h.pay j v,cell]
    rw [p] at ub
    exact ub


/-- Two transverse arms of an original j-blocker. -/
def arm₁ (c : Column m t) (q : K) (j : J) : Bool :=
  if q = 0 then c.H (tip t j false) else true

def arm₂ (c : Column m t) (q : K) (j : J) : Bool :=
  if q = 1 then c.H (tip t j false) else c.H (tip t j true)

def centerArms (c : Column m t) (q : K) :=
  if q = 0 then (c.H (exterior t 1)).toNat + (c.H (exterior t 2)).toNat
  else 1 + (c.H (exterior t 0)).toNat

def sideArms (c : Column m t) (q : K) :=
  total rows fun j => (arm₁ c q j).toNat + (arm₂ c q j).toNat

/-- Count the seven transverse pairs with the extra missing.
The two remaining K pairs contribute at most two arms in total since
neither can have a deletion paying for a blocker. -/
theorem lower (c : Column m t) (q : K) (rest : Nat)
    (lastTwo : rest ≤ 2)
    (degrees : (if q = 0 then 10 else 11) ≤ centerArms c q + sideArms c q + rest)
    (oddRows : ∀ j, arm₁ c q j = true → arm₂ c q j = true →
         c.H (path j t q) = true) :
    (if pivot c then 3 else 4) ≤ (pivot c).toNat + number c q := by
  have eqn (j : J) : block c q j =
      (c.H (path j t q) && (arm₁ c q j && arm₂ c q j)) := by
    have opts : ∀ v : K, v=0 ∨ v=1 ∨ v=2 := by decide +kernel
    rcases opts q with rfl | rfl | rfl <;> simp [block,arm₁,arm₂]
  have one (j : J) :
      (arm₁ c q j).toNat + (arm₂ c q j).toNat ≤ 1 + (block c q j).toNat := by
    rw [eqn j]
    cases a : arm₁ c q j <;> cases b : arm₂ c q j
    · simp
    · simp
    · simp
    · simp [oddRows j a b]
  have h := totalLe rows _ _ (fun j _ => one j)
  change sideArms c q ≤ total rows (fun j => 1 + (block c q j).toNat) at h
  rw [Core75.add, Core75.const] at h
  change sideArms c q ≤ 4 + number c q at h
  have cost : centerArms c q ≤ (if q = 0 then 2 * (pivot c).toNat
              else 1 + (pivot c).toNat) := by
    unfold centerArms pivot
    rw [c.square]
    by_cases eq : q = 0 <;> cases c.H (exterior t 1) <;>
      cases c.H (exterior t 2) <;> simp [eq]
  by_cases eq : q = 0 <;> cases p : pivot c <;>
    simp [eq,p] at cost degrees h ⊢ <;> omega


def e₁ (t q : K) (j : J) :=
  if q = 0 then tip t j false else if q = 1 then 1+j.val else 9+j.val
def e₂ (t q : K) (j : J) := if q = 1 then tip t j false else tip t j true

/-- Physical addresses of the two transverse ordinary arms are outside
the entire permitted removal set. -/
private theorem regular : ∀ (t q : K) (j : J),
    1 ≤ e₁ t q j % 8 ∧ e₁ t q j % 8 ≤ 4 ∧
    1 ≤ e₂ t q j % 8 ∧ e₂ t q j % 8 ≤ 4 := by decide +kernel

private theorem special : ∀ (t q : K) (j : J),
    path j t q ≠ 0 ∧ ¬ (1 ≤ path j t q % 8 ∧ path j t q % 8 ≤ 4) := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 15000000 in
private theorem inj : ∀ (j a : J) (t q b d : K),
    path j t q = path a b d → j = a ∧ t = b ∧ q = d := by decide +kernel

/-- The deletion at a ray is compulsory when the old graph blocked the
additional exterior edge there. -/
theorem pay (c : Column m t) (q : K) (G : Nat → Bool)
    (centerJ : ∀ j : J, c.H (1+j.val) = true ∧ c.H (9+j.val) = true)
    (removed : ∀ e, c.H e = true → G e = false →
       e = 0 ∨ ∃ a b d, m a b = some d ∧ e = path a b d)
    (clean : ∀ j, ¬ (G (exterior t q) = true ∧ G (e₁ t q j) = true ∧
          G (e₂ t q j) = true ∧ G (path j t q) = true))
    (added : G (exterior t q) = true) :
    ∀ j, block c q j = true → m j t = some q := by
  have keep (e : Nat) (lo : 1 ≤ e%8) (hi : e%8 ≤ 4) (old : c.H e = true) :
      G e = true := by
    cases g : G e
    · rcases removed e old g with h | ⟨a,b,d,_,w⟩
      · omega
      · exact False.elim ((special b d a).2 (w ▸ And.intro lo hi))
    · rfl
  intro j hj
  have yes : c.H (path j t q) = true ∧ c.H (e₁ t q j) = true ∧
      c.H (e₂ t q j) = true := by
    have opts : ∀ v : K, v=0 ∨ v=1 ∨ v=2 := by decide +kernel
    rcases opts q with rfl | rfl | rfl <;>
      simpa [block,e₁,e₂,(centerJ j).1,(centerJ j).2] using hj
  obtain ⟨a,b,d,f⟩ := regular t q j
  have omitted : G (path j t q) = false := by
    cases g : G (path j t q)
    · rfl
    · exact False.elim (clean j ⟨added, keep _ a b yes.2.1,keep _ d f yes.2.2,g⟩)
  rcases removed _ yes.1 omitted with zero | ⟨i,u,v,mark,w⟩
  · exact False.elim ((special t q j).1 zero)
  · obtain ⟨rfl,rfl,rfl⟩ := inj _ _ _ _ _ _ w
    exact mark


def nearK (t q u : K) := 8 * (exterior t q / 8) + 5 + u.val
def farK (t q u : K) := 8 * high (exterior t q) + 5 + u.val
def copyK (t q u : K) := exterior t q + 8 * 2^(5+u.val)

def inner (a : Nat) := 0 < a ∧ a / 8 % 32 < 2

private theorem addresses : ∀ t q u : K, u ≠ t →
    inner (nearK t q u) ∧ inner (farK t q u) ∧ inner (copyK t q u) := by
  unfold inner
  decide +kernel

private theorem away : ∀ (j : J) (t q : K), ¬ inner (path j t q) := by
  unfold inner
  decide +kernel

def others (t : K) := ts.filter fun u => u != t
def rest (c : Column m t) (q : K) :=
  total (others t) fun u => (c.H (nearK t q u)).toNat + (c.H (farK t q u)).toNat

theorem lastTwo (c : Column m t) (q : K) (G : Nat → Bool)
    (removed : ∀ e, c.H e = true → G e = false →
       e = 0 ∨ ∃ a b d, m a b = some d ∧ e = path a b d)
    (clean : ∀ u : K, u ≠ t → ¬ (G (exterior t q) = true ∧ G (nearK t q u) = true ∧
          G (farK t q u) = true ∧ G (copyK t q u) = true))
    (added : G (exterior t q) = true)
    (odd : ∀ u : K, u ≠ t → c.H (nearK t q u) = true → c.H (farK t q u) = true →
       c.H (copyK t q u) = true) :
    rest c q ≤ 2 := by
  have keep (e : Nat) (h : inner e) (old : c.H e = true) : G e = true := by
    cases g : G e
    · rcases removed e old g with zero | ⟨a,b,d,_,w⟩
      · have := h.1
        omega
      · exact False.elim (away _ _ _ (w ▸ h))
    · rfl
  have each (u : K) (mem : u ∈ others t) :
      (c.H (nearK t q u)).toNat + (c.H (farK t q u)).toNat ≤ 1 := by
    have ne : u ≠ t := by
      have val := (List.mem_filter.mp mem).2
      simpa using val
    obtain ⟨a,b,d⟩ := addresses t q u ne
    cases x : c.H (nearK t q u) <;> cases y : c.H (farK t q u)
    · decide
    · decide
    · decide
    · exact False.elim (clean u ne ⟨added,keep _ a x,keep _ b y,keep _ d (odd u ne x y)⟩)
  have h := totalLe (others t) _ _ each
  have size : ∀ v : K,(others v).length=2 := by decide +kernel
  rw [Core75.const,size] at h
  exact h


/-- Local physical interface. The degree and parity premises concern only
the listed spokes. The clean premises exclude the six relevant squares.
Normalizing a full graph and deriving its degree bounds are separate steps. -/
theorem physical (c : Column m t) (q : K) (G : Nat → Bool)
    (centerJ : ∀ j : J, c.H (1+j.val) = true ∧ c.H (9+j.val) = true)
    (removed : ∀ e, c.H e = true → G e = false →
       e = 0 ∨ ∃ a b d, m a b = some d ∧ e = path a b d)
    (missing : c.H (exterior t q) = false)
    (added : G (exterior t q) = true)
    (cleanJ : ∀ j, ¬ (G (exterior t q) = true ∧ G (e₁ t q j) = true ∧
          G (e₂ t q j) = true ∧ G (path j t q) = true))
    (cleanK : ∀ u : K, u ≠ t → ¬ (G (exterior t q) = true ∧ G (nearK t q u) = true ∧
          G (farK t q u) = true ∧ G (copyK t q u) = true))
    (oddJ : ∀ j, arm₁ c q j = true → arm₂ c q j = true →
         c.H (path j t q) = true)
    (oddK : ∀ u : K, u ≠ t → c.H (nearK t q u) = true → c.H (farK t q u) = true →
       c.H (copyK t q u) = true)
    (degrees : (if q = 0 then 10 else 11) ≤ centerArms c q + sideArms c q + rest c q) :
    pivot c = false ∧ 4 ≤ price m (exterior t q) := by
  have r := lastTwo c q G removed cleanK added oddK
  have e : Extra c q := ⟨missing, pay c q G centerJ removed cleanJ added,
    lower c q _ r degrees oddJ⟩
  exact ⟨noSpoke c q e, four m t q c e⟩

#print axioms physical
#print axioms lastTwo
#print axioms pay
#print axioms lower
#print axioms noSpoke
#print axioms four
end NoSpoke88
