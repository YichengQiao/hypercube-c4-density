import Pay91
namespace Fee92
open Core75 Fold75 Degree75 Balance75 Bound75 Repair75 Edge76 Budget76
open Problem76.Instance
set_option maxHeartbeats 1600000
set_option maxRecDepth 6400

private noncomputable def chargeTo (A:Graph)(x:Nat)(i j:Axis)(e:Key):Nat:=by
  classical
  exact if j≠i ∧ target x i j e then w A e else 0

/-- For a fixed slot and a second physical edge there is at most one
    transverse direction of a square containing both. -/
private theorem uniqueCharge (A:Graph)(x:Nat)(i:Axis)(e:Key):
    total axes (fun j=>chargeTo A x i j e)≤w A e:=by
  classical
  by_cases u:∃b,b≠i ∧ target x i b e
  · obtain ⟨b,bi,hb⟩:=u
    have v:=totalLe axes (fun j=>chargeTo A x i j e) (fun j=>if j=b then w A e else 0) (by
      intro j _
      dsimp only [chargeTo]
      split
      · rename_i h
        have p:=tag x i j b e h.1 bi h.2 hb
        rw [if_pos p];exact Nat.le_refl _
      · exact Nat.zero_le _)
    simpa only [pick axes Sites75.nodup,if_pos (Sites75.member _)] using v
  have a(j:Axis):chargeTo A x i j e=0:=by
    unfold chargeTo
    exact if_neg (fun h=>u ⟨j,h⟩)
  simp only [a,const,Nat.mul_zero,Nat.zero_le]

private theorem transpose (C:Axis→Key→Nat):
    total axes (fun j=>Edge76.sum (C j))=Edge76.sum (fun e=>total axes fun j=>C j e):=by
  unfold Edge76.sum
  rw [swapTotals]
  apply totalCong
  intro i _
  exact swapTotals axes (lower i) (fun j x=>C j (i,x))

theorem row (M A:Graph)(i:Axis)(x:Nat)(hx:x∈V):
    total axes (fun j=>Pay91.fee M A i j x)≤edgeCount A*(on M x i).toNat:=by
  by_cases m:on M x i=true
  · have point(j:Axis):Pay91.fee M A i j x≤Edge76.sum (chargeTo A x i j):=by
      by_cases t:Pay91.fee M A i j x=1
      · obtain ⟨ij,_,e,ev,et,ea⟩:=Pay91.hit _ _ _ _ _ hx t
        have p:=Edge76.le (single e 1) (chargeTo A x i j) (by
          intro u _
          by_cases g:u=e
          · subst u
            simp [single,chargeTo,Ne.symm ij,et,ea]
          · simp [single,g])
        rw [singles e ev]at p
        rw [t];exact p
      have u:Pay91.fee M A i j x≤1:=by unfold Pay91.fee;split<;>omega
      omega
    have r:=totalLe axes _ _ (fun j _=>point j)
    rw [transpose] at r
    have p:=Edge76.le (fun e=>total axes fun j=>chargeTo A x i j e) (w A)
      (fun e _=>uniqueCharge A x i e)
    rw [mass]at p
    rw [m,Bool.toNat_true,Nat.mul_one]
    exact Nat.le_trans r p
  have f(j:Axis):Pay91.fee M A i j x=0:=by simp [Pay91.fee,m]
  simp only [f,const,Nat.mul_zero,Nat.zero_le]

/-- Horizontal full squares in the union, counted with four origins
    and two axis orders. No agreement on vertical edges is required. -/
theorem cap (g r:Graph)(k:Axis)(f:free g)(o:oddShores r k):
    horFaces (on (Mix91.union g r)) k solid≤8*delta r g*delta g r:=by
  let M:=extras r g
  let A:=extras g r
  have h:horFaces (on (Mix91.union g r)) k solid≤Subset85.totalP (Subset85.four (Pay91.fee M A)):=by
    apply totalLe;intro i _
    apply totalLe;intro j _
    dsimp only [hor]
    split
    · exact Nat.zero_le _
    rename_i q
    apply totalLe;intro x hx
    exact Pay91.face g r k i j x hx (fun t=>q (.inr (.inr t))) (fun t=>q (.inl t)) (fun t=>q (.inr (.inl t))) f o
  rw [Subset85.times,Subset85.bridge] at h
  have a:Charge79.sum (fun i x=>total axes fun j=>Pay91.fee M A i j x)≤
      Charge79.sum (fun i x=>edgeCount A*Exchange85.marked M i x):=by
    apply totalLe;intro i _
    apply totalLe;intro x hx;exact row _ _ _ _ hx
  have u:Charge79.sum (fun i x=>edgeCount A*Exchange85.marked M i x)=
      edgeCount A*Charge79.sum (Exchange85.marked M):=by
    unfold Charge79.sum
    simp only [scale]
  rw [u,Exchange85.weight]at a
  change _≤delta g r*(2*delta r g) at a
  have v:=Nat.le_trans h (Nat.mul_le_mul_left 4 a)
  rw [Nat.mul_comm (delta g r),←Nat.mul_assoc,←Nat.mul_assoc]at v
  exact v

#print axioms row
#print axioms cap
end Fee92
