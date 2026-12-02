import Std

namespace LocalCaps63

abbrev Mask := Nat → Bool
def Sub (x y : Mask) : Prop := ∀e, x e=true → y e=true
def Free (faces : List (List Nat)) (g : Mask) : Prop :=
  ∀ f∈faces, ∃e∈f,g e=false
def NoConflict (active a b : Mask) : Prop :=
  ∀ e, active e=true → a e=true → b e=false
def pairCount (edges : List Nat) (a b : Mask) : Nat :=
  (edges.map fun e=>(a e).toNat+(b e).toNat).sum
def add (a : Mask) (e : Nat) : Mask := fun k=>if k=e then true else a k
def Maximal (edges : List Nat) (faces : List (List Nat)) (a : Mask) : Prop :=
  ∀e∈edges, a e=true ∨ ¬Free faces (add a e)

private theorem down {faces} {a b : Mask} (sub : Sub a b) (fb : Free faces b) : Free faces a := by
  intro f hf
  obtain ⟨e,he,h⟩:=fb f hf
  refine ⟨e,he,?_⟩
  cases ha : a e with
  | false => rfl
  | true => have hh:=sub e ha; simp [h] at hh

private theorem addSub (a : Mask) (e : Nat) : Sub a (add a e) := by
  intro k hk; simp [add,hk]
private theorem addMono {a b : Mask} (s : Sub a b) (e : Nat) : Sub (add a e) (add b e) := by
  intro k h; by_cases z:k=e
  · simp [add,z]
  · simp [add,z] at h ⊢; exact s k h

/-- Extend a square-free horizontal graph to inclusion maximality on all declared edges. -/
theorem maximalExtension (edges : List Nat) (faces : List (List Nat)) (a : Mask) (ha : Free faces a) :
    ∃A, Sub a A ∧ Free faces A ∧ Maximal edges faces A := by
  induction edges generalizing a with
  | nil => exact ⟨a,fun _ h=>h,ha,by simp [Maximal]⟩
  | cons e es ih =>
    by_cases legal : Free faces (add a e)
    · obtain ⟨A,s,h,m⟩:=ih (add a e) legal
      refine ⟨A,fun k hk=>s k (addSub a e k hk),h,?_⟩
      intro k hk; rcases List.mem_cons.mp hk with rfl|hh
      · exact Or.inl (s k (by simp [add]))
      · exact m k hh
    · obtain ⟨A,s,h,m⟩:=ih a ha
      refine ⟨A,s,h,?_⟩
      intro k hk; rcases List.mem_cons.mp hk with rfl|hh
      · exact Or.inr (fun bad=>legal (down (addMono s k) bad))
      · exact m k hh

/-- Fill the bottom mask and remove from the top precisely those newly blocked edges. -/
def clear (active a b : Mask) : Mask := fun e=>b e && !(active e && a e)

theorem raise (edges : List Nat) (faces : List (List Nat)) (active a b A : Mask)
    (s : Sub a A) (hb : Free faces b) (c : NoConflict active a b) :
    Free faces (clear active A b) ∧ NoConflict active A (clear active A b) ∧
    pairCount edges a b ≤ pairCount edges A (clear active A b) := by
  refine ⟨down (b:=b) ?_ hb,?_,?_⟩
  · intro e h; exact (Bool.and_eq_true_iff.mp h).1
  · intro e he h; simp [clear,he,h]
  · induction edges with
    | nil => exact Nat.le_refl _
    | cons e es ih =>
      have ss:=s e;have cc:=c e
      have bound : (a e).toNat+(b e).toNat ≤(A e).toNat+(clear active A b e).toNat := by
        cases ha : a e <;> cases ht : b e <;> cases hA : A e <;> cases hact : active e <;>
          simp [clear,ha,ht,hA,hact] at ss cc ⊢
      simp only [pairCount,List.map_cons,List.sum_cons] at ih ⊢
      omega

/-- Sharp reduction to maximal bottom graphs with all blocked upper edges cleared. -/
theorem maximalCriterion (edges : List Nat) (faces : List (List Nat)) (active : Mask) (bound : Nat) :
    (∀ a b, Free faces a → Free faces b → NoConflict active a b → pairCount edges a b ≤ bound) ↔
    (∀ A b, Free faces A → Maximal edges faces A → Free faces b →
      NoConflict active A b → pairCount edges A b ≤ bound) := by
  constructor
  · intro h A b hA _ hb hc; exact h A b hA hb hc
  · intro h a b ha hb hc
    obtain ⟨A,s,hA,m⟩:=maximalExtension edges faces a ha
    obtain ⟨hB,hc',le⟩:=raise edges faces active a b A s hb hc
    exact Nat.le_trans le (h A _ hA m hB hc')

def Hits (fs : List (List Nat)) (deleted : List Nat) : Prop :=
  ∀f∈fs,∃e∈f,e∈deleted
def Budget (fs : List (List Nat)) (k : Nat) : Prop :=
  ∃deleted : List Nat, deleted.length≤k ∧ Hits fs deleted
def residual (fs : List (List Nat)) (e : Nat) :=
  fs.filter fun f => !(f.contains e)

/-- Pick any remaining full square. The exact hitting-set recurrence may branch
on its four edges, and only on those edges. -/
theorem coverRecurrence (fs : List (List Nat)) (p : List Nat) (hp : p∈fs) (k : Nat) :
    Budget fs (k+1) ↔ ∃e∈p,Budget (residual fs e) k := by
  constructor
  · rintro ⟨del,hlen,hit⟩
    obtain ⟨e,he,mem⟩:=hit p hp
    refine ⟨e,he,del.erase e,?_,?_⟩
    · rw [List.length_erase_of_mem mem]; have pos:=List.length_pos_of_mem mem;omega
    · intro f hf
      obtain ⟨hf,absent⟩:=List.mem_filter.mp hf
      have no : e∉f := by simpa using absent
      obtain ⟨x,hx,hm⟩:=hit f hf
      have neq : x≠e := by intro eqn;exact no (eqn ▸ hx)
      exact ⟨x,hx,(List.mem_erase_of_ne neq).mpr hm⟩
  · rintro ⟨e,_,del,hlen,hit⟩
    refine ⟨e::del,by simp;omega,?_⟩
    intro f hf
    by_cases s : e∈f
    · exact ⟨e,s,by simp⟩
    · obtain ⟨x,hx,hm⟩:=hit f (List.mem_filter.mpr ⟨hf, by simpa using s⟩)
      exact ⟨x,hx,List.mem_cons_of_mem _ hm⟩

inductive Position where
  | lower : Nat→Position
  | upper : Nat→Position
  | cross : Nat→Position

def selected (a b holes : Mask) : Position→Bool
  | .lower x => a x
  | .upper x => b x
  | .cross x => !holes x

def active (ends : Nat→Nat×Nat) (holes : Mask) : Mask :=
  fun e=> !holes (ends e).1 && !holes (ends e).2

/-- Physical faces are the two lifts of each horizontal face and the square
over each horizontal edge with its two actual crossing endpoints. -/
def gluedFaces (edges : List Nat) (faces : List (List Nat)) (ends : Nat→Nat×Nat) :
    List (List Position) :=
  faces.map (List.map Position.lower) ++ faces.map (List.map Position.upper) ++
    edges.map fun e=>[.lower e,.upper e,.cross (ends e).1,.cross (ends e).2]

theorem physical (edges : List Nat) (faces : List (List Nat)) (ends : Nat→Nat×Nat)
    (a b holes : Mask) :
    (∀f∈gluedFaces edges faces ends, ∃s∈f, selected a b holes s=false) ↔
    Free faces a ∧ Free faces b ∧
      (∀e∈edges,active ends holes e=true→a e=true→b e=false) := by
  constructor
  · intro h
    refine ⟨?_,?_,?_⟩
    · intro f hf
      obtain ⟨s,hs,off⟩:=h (f.map Position.lower) (by
        simp only [gluedFaces,List.mem_append];exact Or.inl (Or.inl (List.mem_map.mpr ⟨f,hf,rfl⟩)))
      obtain ⟨x,hx,rfl⟩:=List.mem_map.mp hs; exact ⟨x,hx,off⟩
    · intro f hf
      obtain ⟨s,hs,off⟩:=h (f.map Position.upper) (by
        simp only [gluedFaces,List.mem_append];exact Or.inl (Or.inr (List.mem_map.mpr ⟨f,hf,rfl⟩)))
      obtain ⟨x,hx,rfl⟩:=List.mem_map.mp hs; exact ⟨x,hx,off⟩
    · intro e he ha hb
      have x:=h [.lower e,.upper e,.cross (ends e).1,.cross (ends e).2]
        (by simp only [gluedFaces,List.mem_append]; exact Or.inr (List.mem_map.mpr ⟨e,he,rfl⟩))
      obtain ⟨s,hs,off⟩:=x
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
      rcases hs with rfl|rfl|rfl|rfl <;> simp [selected,active,hb] at off ha ⊢ <;> simp_all
  · rintro ⟨h0,h1,c⟩ f hf
    obtain (hf|hf)|hf:=List.mem_append.mp hf |> fun h=>h.imp List.mem_append.mp id
    · obtain ⟨z,hz,rfl⟩:=List.mem_map.mp hf
      obtain ⟨x,hx,off⟩:=h0 z hz
      exact ⟨.lower x,List.mem_map.mpr ⟨x,hx,rfl⟩,off⟩
    · obtain ⟨z,hz,rfl⟩:=List.mem_map.mp hf
      obtain ⟨x,hx,off⟩:=h1 z hz
      exact ⟨.upper x,List.mem_map.mpr ⟨x,hx,rfl⟩,off⟩
    · obtain ⟨e,he,rfl⟩:=List.mem_map.mp hf
      cases l : holes (ends e).1 with
      | true => exact ⟨.cross (ends e).1,by simp,by simp [selected,l]⟩
      | false =>
        cases r : holes (ends e).2 with
        | true => exact ⟨.cross (ends e).2,by simp,by simp [selected,r]⟩
        | false =>
          cases x : a e with
          | false => exact ⟨.lower e,by simp,x⟩
          | true => exact ⟨.upper e,by simp,c e he (by simp [active,l,r]) x⟩

/-- Assign arbitrary values outside the finite edge list. Gating activity by
membership connects the physical statement directly to maximalCriterion. -/
theorem physicalCriterion (edges : List Nat) (faces : List (List Nat)) (ends : Nat→Nat×Nat)
    (holes : Mask) (bound : Nat) :
    (∀a b, (∀f∈gluedFaces edges faces ends, ∃s∈f, selected a b holes s=false) →
      pairCount edges a b ≤ bound) ↔
    (∀A b, Free faces A → Maximal edges faces A → Free faces b →
      NoConflict (fun e => edges.contains e && active ends holes e) A b →
      pairCount edges A b ≤ bound) := by
  rw [←maximalCriterion]
  have wrap (a b : Mask) :
      NoConflict (fun e => edges.contains e && active ends holes e) a b ↔
      ∀e∈edges,active ends holes e=true→a e=true→b e=false := by
    constructor
    · intro h e he act; exact h e (by simp [he,act])
    · intro h e hx; obtain ⟨he,ha⟩:=Bool.and_eq_true_iff.mp hx
      exact h e (by simpa using he) ha
  constructor
  · intro h a b ha hb c
    exact h a b ((physical _ _ _ _ _ _).mpr ⟨ha,hb,(wrap _ _).mp c⟩)
  · intro h a b g
    obtain ⟨ha,hb,c⟩:=(physical _ _ _ _ _ _).mp g
    exact h a b ha hb ((wrap _ _).mpr c)

/-- With the allowed upper edge set fixed, removing a list of edges works
exactly when that list hits each square that was fully allowed. -/
theorem deleteCriterion (faces : List (List Nat)) (avail : Mask) (removed : List Nat) :
    Free faces (fun e=>avail e && !(removed.contains e)) ↔
    Hits (faces.filter (fun f=>f.all avail)) removed := by
  constructor
  · intro h f hf
    obtain ⟨hf,full⟩:=List.mem_filter.mp hf
    obtain ⟨e,he,off⟩:=h f hf
    have yes:=List.all_eq_true.mp full e he
    exact ⟨e,he,by simpa [yes] using off⟩
  · intro h f hf
    by_cases full : f.all avail=true
    · obtain ⟨e,he,cut⟩:=h f (List.mem_filter.mpr ⟨hf,full⟩)
      exact ⟨e,he,by simp [cut]⟩
    · apply Classical.byContradiction;intro absent
      apply full;apply List.all_eq_true.mpr
      intro e he
      cases q : avail e with
      | true => rfl
      | false => exact False.elim (absent ⟨e,he,by simp [q]⟩)

/-- The saturated two-layer multiplicity of a horizontal edge. It counts one
copy in the union and a second common copy only when the crossing square is open. -/
def multiplicity (act A B : Mask) (e : Nat) : Nat :=
  (A e || B e).toNat + (A e && B e && !(act e)).toNat

/-- Both layers can be independently saturated for any coordinatewise
nondecreasing objective. Each maximizing candidate vector is itself attainable. -/
theorem maximalVectors (edges : List Nat) (faces : List (List Nat)) (act : Mask) :
    (∀a b, Free faces a → Free faces b → NoConflict act a b →
      ∃A B, Free faces A ∧ Maximal edges faces A ∧ Free faces B ∧ Maximal edges faces B ∧
      ∀e, (a e).toNat+(b e).toNat≤multiplicity act A B e) ∧
    (∀A B, Free faces A → Free faces B →
      ∃a b, Free faces a ∧ Free faces b ∧ NoConflict act a b ∧
      ∀e, (a e).toNat+(b e).toNat=multiplicity act A B e) := by
  constructor
  · intro a b fa fb c
    obtain ⟨A,sa,fa',ma⟩:=maximalExtension edges faces a fa
    obtain ⟨B,sb,fb',mb⟩:=maximalExtension edges faces b fb
    refine ⟨A,B,fa',ma,fb',mb,?_⟩
    intro e
    have s:=sa e;have t:=sb e;have conflict:=c e
    cases av : a e <;> cases bv : b e <;> cases ah : A e <;> cases bh : B e <;> cases ac : act e <;>
      simp [multiplicity,av,bv,ah,bh,ac] at s t conflict ⊢
  · intro A B fa fb
    refine ⟨A,clear act A B,fa,down (b:=B) (fun _ h=>(Bool.and_eq_true_iff.mp h).1) fb,
      (by intro e he ha; simp [clear,he,ha]),?_⟩
    intro e;cases av : A e <;> cases bv : B e <;> cases ac : act e <;> simp [clear,multiplicity,av,bv,ac]

end LocalCaps63

