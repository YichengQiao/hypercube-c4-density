import FirstRow

namespace Q8Batch
open Q8PlaneParity Q8ProfileCertificate
set_option maxRecDepth 70000
set_option maxHeartbeats 2000000

/-- The sparse physical edge has endpoints e/8 and e/8 xor 2^(e%8). -/
def legal (e : Nat) : Bool := decide (e<2048) && !(e/8).testBit (e%8)
def toggle (w : List Nat) (e : Nat) := par w (fun a => a==e)
def dirMask : List Nat → Nat
  | [] => 0
  | e::w => (2^(e%8)) ^^^ dirMask w
def keep (m : Nat) := (List.finRange 8).any fun i =>
  m==2^i.val || m==255-2^i.val

private theorem pmix (a b c d : Bool) : xor (xor a b) (xor c d) = xor (xor a c) (xor b d) := by
  cases a <;> cases b <;> cases c <;> cases d <;> rfl
private theorem plin (l : List Nat) (f g : Nat → Bool) :
    par l (fun x => xor (f x) (g x)) = xor (par l f) (par l g) := by
  induction l with | nil => rfl | cons a l ih => simp only [par,ih]; exact pmix ..
private theorem pcong (xs : List Nat) (f g : Nat → Bool) (h : ∀x∈xs, f x=g x) :
    par xs f=par xs g := by
  induction xs with
  | nil => rfl
  | cons x xs ih => change xor _ _ = xor _ _; rw [h x (by simp), ih (fun y hy => h y (by simp [hy]))]
private theorem pzero (l : List Nat) : par l (fun _ => false)=false := by
  induction l with | nil => rfl | cons x l ih => simp [par,ih]

theorem toggle_mem (w : List Nat) (h : w.Nodup) (e : Nat) : toggle w e = w.contains e := by
  induction w with
  | nil => rfl
  | cons a t ih =>
    have hh := List.nodup_cons.mp h
    change xor (a==e) (toggle t e) = _
    rw [ih hh.2]
    by_cases he : a=e
    · subst e
      have no : t.contains a=false := by simpa using hh.1
      simp [no,hh.1]
    · have d : (a==e)=false := by simp [he]
      simp [d,he,Ne.symm he]

private theorem singleton (e : Nat) (he : legal e=true) (i : Ax) :
    par (anchors i) (fun x => e==8*x+i.val) = decide (e%8=i.val) := by
  by_cases h : e%8=i.val
  · have valid := Bool.and_eq_true_iff.mp he
    have eqn (x : Nat) : (e==8*x+i.val) = (x==e/8) := by
      apply Bool.eq_iff_iff.mpr
      simp only [beq_iff_eq]; omega
    rw [pcong _ _ _ (fun x _ => eqn x)]
    have nd : ∀j : Ax, (anchors j).Nodup := by decide +kernel
    have p := toggle_mem (anchors i) (nd i) (e/8)
    change par (anchors i) (fun x => x==e/8) = _ at p
    rw [p,decide_eq_true h]
    apply List.contains_iff_mem.mpr
    apply List.mem_filter.mpr
    refine ⟨List.mem_range.mpr (by have := of_decide_eq_true valid.1;omega),?_⟩
    simpa [←h] using valid.2
  · rw [pcong _ _ (fun _ => false) (by
      intro x _
      have hi := i.isLt
      have ne : e≠8*x+i.val := by omega
      simp [ne]),pzero]
    simp [h]

theorem col_toggle (w : List Nat) (hw : ∀e∈w,legal e=true) (i : Ax) :
    col (toggle w) i = (dirMask w).testBit i.val := by
  induction w with
  | nil =>
    change par (anchors i) (fun _ => false) = _
    rw [pzero]; simp [dirMask]
  | cons e w ih =>
    change par (anchors i) (fun x => xor (e==8*x+i.val) (toggle w (8*x+i.val))) = _
    rw [plin,singleton e (hw e (by simp)) i,dirMask,Nat.testBit_xor,Nat.testBit_two_pow]
    exact congrArg (xor (decide (e%8=i.val))) (ih fun y hy => hw y (by simp [hy]))

theorem maskBound (w : List Nat) : dirMask w < 256 := by
  induction w with
  | nil => decide
  | cons e w ih =>
    apply Nat.xor_lt_two_pow (n:=8) _ ih
    have one : ∀ i : Fin 8, 2^i.val < 2^8 := by decide
    exact one ⟨e%8,Nat.mod_lt e (by decide)⟩

private theorem table : ∀m : Fin 256,
    keep m.val = decide (crossings (fun i => m.val.testBit i.val)=7) := by decide +kernel

theorem row_excludes_A (w : List Nat) (hw : ∀e∈w, legal e=true) (h : keep (dirMask w)=false)
    (g : Graph) (hm : FamilyMatch (toggle w) g) : ¬ isA g := by
  apply no_A_from_families _ _ hm
  have c : col (toggle w) = fun i => (dirMask w).testBit i.val := funext (col_toggle w hw)
  rw [c]
  have t := table ⟨dirMask w,maskBound w⟩
  rw [h] at t
  simpa using t.symm

def unpack : Nat → Nat → List Nat
  | 0, _ => []
  | k+1, n => n%2048 :: unpack k (n/2048)
def validRow (n : Nat) := (unpack 15 n).all legal && decide (unpack 15 n).Nodup
def admitted (n : Nat) := keep (dirMask (unpack 15 n))

def summary (rows : List Nat) : Nat × Nat × Bool :=
  (rows.length,rows.countP admitted,rows.all validRow)
theorem appendSummary (l r : List Nat) :
    summary (l++r) = ((summary l).1 + (summary r).1,
      (summary l).2.1 + (summary r).2.1, (summary l).2.2 && (summary r).2.2) := by
  simp [summary,List.countP_append]

theorem member_excludes (rows : List Nat) (ok : rows.all validRow=true)
    (n : Nat) (hn : n∈rows) (hr : admitted n=false) (g : Graph)
    (hm : FamilyMatch (toggle (unpack 15 n)) g) : ¬ isA g := by
  have h := List.all_eq_true.mp ok n hn
  exact row_excludes_A _ (List.all_eq_true.mp (Bool.and_eq_true_iff.mp h).1) hr g hm

#print axioms col_toggle
#print axioms row_excludes_A
end Q8Batch
