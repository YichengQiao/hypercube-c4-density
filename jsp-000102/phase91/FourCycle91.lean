import Core75

namespace FourCycle91
open Core75

set_option maxHeartbeats 1000000

private theorem another (g : Graph) (x : Nat) (h : deg g x = 2) (i : Axis) :
    ∃ j, j ≠ i ∧ on g x j = true := by
  apply Classical.byContradiction
  intro n
  have u : deg g x ≤ total axes (fun j => if j = i then 1 else 0) := by
    apply totalLe
    intro j _
    by_cases e : j = i
    · subst j
      cases v : on g x i <;> simp [v]
    · cases v : on g x j
      · simp [v,e]
      · exact False.elim (n ⟨j,e,v⟩)
  rw [pick axes (by decide +kernel) i (fun _ => 1)] at u
  split at u <;> omega

private theorem positive (g : Graph) (x : Nat) (i : Axis) (h : on g x i = true) :
    0 < deg g x := by
  have u : total axes (fun j => if j = i then 1 else 0) ≤ deg g x := by
    apply totalLe
    intro j _
    by_cases e : j = i
    · subst j
      simp [h]
    · simp [e]
  have seen : ∀ k : Axis, k ∈ axes := by decide +kernel
  rw [pick axes (by decide +kernel) i (fun _ => 1), if_pos (seen i)] at u
  exact u

private theorem active (g : Graph) (h : 0 < total V (deg g)) :
    ∃ x ∈ V, 0 < deg g x := by
  apply Classical.byContradiction
  intro n
  have z : total V (deg g) = total V (fun _ => 0) := by
    apply totalCong
    intro x hx
    have b : ¬0 < deg g x := fun q => n ⟨x,hx,q⟩
    omega
  rw [const] at z
  omega

private theorem marked (xs : List Nat) (nd : xs.Nodup) (g : Graph)
    (h : ∀ x ∈ xs, x ∈ V ∧ deg g x = 2) :
    xs.length * 2 ≤ total V (deg g) := by
  let f := fun (v x : Nat) => if x = v then 2 else 0
  have a : total V (fun v => total xs (f v)) ≤ total V (deg g) := by
    apply totalLe
    intro v _
    unfold f
    rw [pick xs nd v (fun _ => 2)]
    split
    · rename_i e
      rw [(h v e).2]
      exact Nat.le_refl 2
    · exact Nat.zero_le _
  rw [swapTotals] at a
  have b : total xs (fun x => total V (fun v => f v x)) =
      total xs (fun _ => 2) := by
    apply totalCong
    intro x e
    have c : (fun v => f v x) = (fun v => if v = x then 2 else 0) := by
      funext v
      simp [f,eq_comm]
    rw [c, pick V List.nodup_range x (fun _ => 2), if_pos (h x e).1]
  rw [b,const] at a
  exact a

private theorem fixedBit (x : Nat) {i j : Axis} (h : i ≠ j) :
    (step x i).testBit j.val = x.testBit j.val := by
  have v : i.val ≠ j.val := fun e => h (Fin.ext e)
  simp [step,Nat.testBit_xor,Nat.testBit_two_pow,v,Ne.symm v]

private theorem changed (x : Nat) (i : Axis) :
    (step x i).testBit i.val ≠ x.testBit i.val := by
  simp [step,Nat.testBit_xor,Nat.testBit_two_pow]

private theorem distinct1 (x : Nat) (i : Axis) : x ≠ step x i :=
  fun e => changed x i (congrArg (fun v => v.testBit i.val) e.symm)

private theorem distinct2 (x : Nat) {i j : Axis} (h : i ≠ j) : step x i ≠ step x j := by
  intro e
  apply changed x i
  rw [e,fixedBit x (Ne.symm h)]

private theorem twoSteps (x : Nat) {i k : Axis} (ki : k ≠ i) :
    x ≠ step (step x i) k ∧ ∀ j, step x j ≠ step (step x i) k := by
  constructor
  · intro e
    exact changed x i ((fixedBit (step x i) ki).symm.trans
      (congrArg (fun v => v.testBit i.val) e.symm))
  · intro j
    by_cases h : j = i
    · subst j
      exact distinct1 (step x i) k
    · intro e
      apply changed x i
      rw [←fixedBit (step x i) ki, ←e, fixedBit x h]

private theorem turn (x : Nat) {i j k m : Axis} (ji : j ≠ i) (ki : k ≠ i)
    (e : step (step x i) k = step (step x j) m) : m = i := by
  apply Classical.byContradiction
  intro mi
  apply changed x i
  rw [←fixedBit (step x i) ki, e, fixedBit (step x j) mi, fixedBit x ji]

/-- Four physical edges with nonzero degrees all two form a coordinate square. -/
theorem impossible (g : Graph) (size : edgeCount g = 4)
    (d : ∀ x ∈ V, deg g x = 0 ∨ deg g x = 2) (hf : free g) : False := by
  have eight : total V (deg g) = 8 := by rw [handshake,size]
  obtain ⟨x,hx,pos⟩ := active g (by omega)
  have dx : deg g x = 2 := by have := d x hx; omega
  have next (v : Nat) (hv : v ∈ V) (i : Axis) (e : on g v i = true) :
      step v i ∈ V ∧ deg g (step v i) = 2 := by
    have hh := small v i hv
    have q := positive g (step v i) i ((same g v i).trans e)
    have := d _ hh
    exact ⟨hh,by omega⟩
  obtain ⟨i,_,ei⟩ := another g x dx 0
  obtain ⟨j,ji,ej⟩ := another g x dx i
  have y := next x hx i ei
  have z := next x hx j ej
  obtain ⟨k,ki,ek⟩ := another g (step x i) y.2 i
  obtain ⟨m,mj,em⟩ := another g (step x j) z.2 j
  have p := next _ y.1 k ek
  have r := next _ z.1 m em
  have eq : step (step x i) k = step (step x j) m := by
    apply Classical.byContradiction
    intro ne
    let xs := [x,step x i,step x j,step (step x i) k,step (step x j) m]
    have nd : xs.Nodup := by
      simp [xs,distinct1,distinct2 x (Ne.symm ji), (twoSteps x ki).1,
        (twoSteps x mj).1, (twoSteps x ki).2, (twoSteps x mj).2, ne]
    have b := marked xs nd g (by
      intro v hv
      simp only [xs,List.mem_cons,List.not_mem_nil,or_false] at hv
      rcases hv with e|e|e|e|e <;> subst v
      · exact ⟨hx,dx⟩
      · exact y
      · exact z
      · exact p
      · exact r)
    change 10 ≤ total V (deg g) at b
    omega
  have mi := turn x ji ki eq
  have kj := turn x (Ne.symm ji) mj eq.symm
  subst m
  subst k
  exact hf x (List.mem_range.mp hx) i j (Ne.symm ji) ⟨ei,ej,ek,em⟩

#print axioms impossible
end FourCycle91
