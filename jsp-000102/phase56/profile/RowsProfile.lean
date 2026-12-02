import FirstRow
import LayerSlice

namespace Q8RowsProfile
open Q8Certificate Q8Directions Q8PlaneParity

private def vtx (x : Nat) : Vertex := Fin.ofNat' 256 x
def fromRows (r : Rows) (e : Nat) : Bool :=
  let x := e/8
  decide (vtx (x+2^(e%8)) ∈ r (vtx x))

private theorem from_col (r : Rows) (i : Ax) (x : Nat) :
    fromRows r (8*x+i.val) = decide (vtx (x+2^i.val) ∈ r (vtx x)) := by
  have hi := i.isLt
  have d : (8*x+i.val)/8=x := by omega
  have m : (8*x+i.val)%8=i.val := by omega
  simp [fromRows,d,m]

private theorem physical (u : Vertex) (i : Ax) :
    let x := u.val
    (x < (x ^^^ 2^i.val) ↔ x.testBit i.val = false) ∧
    (x.testBit i.val = false → (x ^^^ 2^i.val)=x+2^i.val ∧ x+2^i.val<256) := by
  revert u i; decide +kernel

private theorem val_vtx (x : Nat) (h : x<256) : (vtx x).val = x := Nat.mod_eq_of_lt h

private theorem member (r : Rows) (g : CubeSubgraph r) (i : Ax) (u v : Vertex) :
    ((u,v) ∈ edgeList r ∧ axis (u,v) = i.val) ↔
      ∃ x ∈ anchors i, fromRows r (8*x+i.val)=true ∧ (vtx x,vtx (x+2^i.val))=(u,v) := by
  constructor
  · rintro ⟨he,ha⟩
    have hbit := (axis_spec g he).2
    rw [ha] at hbit
    have hy : v.val = u.val ^^^ 2^i.val := by rw [← hbit, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
    obtain ⟨lt,mem⟩ := (mem_edgeList r u v).mp he
    have lv : u.val < (u.val ^^^ 2^i.val) := hy ▸ lt
    have b := (physical u i).1.mp lv
    obtain ⟨addr,endBound⟩ := (physical u i).2 b
    have ub : vtx u.val = u := Fin.ext (val_vtx _ u.isLt)
    have vb : vtx (u.val+2^i.val) = v := Fin.ext ((val_vtx _ endBound).trans (hy.trans addr).symm)
    refine ⟨u.val,List.mem_filter.mpr ⟨List.mem_range.mpr u.isLt,by simp [b]⟩,?_,Prod.ext ub vb⟩
    rw [from_col,ub,vb];exact decide_eq_true mem
  · rintro ⟨x,hx,hm,h⟩
    obtain ⟨hx',b'⟩ := List.mem_filter.mp hx
    have hsmall := List.mem_range.mp hx'
    have heq := val_vtx x hsmall
    have b : (vtx x).val.testBit i.val = false := by simpa [heq] using b'
    obtain ⟨addr,endBound⟩ := (physical (vtx x) i).2 b
    rw [heq] at addr endBound
    have hstep := (physical (vtx x) i).1.mpr b
    rw [heq,addr] at hstep
    cases h
    have mem : vtx (x+2^i.val) ∈ r (vtx x) := by simpa [from_col] using hm
    have ed : (vtx x,vtx (x+2^i.val)) ∈ edgeList r :=
      (mem_edgeList ..).mpr ⟨by change (vtx x).val < (vtx _).val; rwa [heq,val_vtx _ endBound],mem⟩
    refine ⟨ed,?_⟩
    have e1 := (axis_spec g ed).2
    rw [heq,val_vtx _ endBound,←addr,←Nat.xor_assoc,Nat.xor_self,Nat.zero_xor] at e1
    have eqdir := (Nat.log2_two_pow.symm.trans ((congrArg Nat.log2 e1).trans Nat.log2_two_pow)).symm
    simpa only [addr] using eqdir

theorem same_count (r : Rows) (g : CubeSubgraph r) (i : Ax) :
    colCount (fromRows r) i = directionCount r i.val := by
  let verts := (anchors i).filter fun x => fromRows r (8*x+i.val)
  let raw := (edgeList r).filter fun e => axis e == i.val
  let label := fun x : Nat => (vtx x,vtx (x+2^i.val))
  let rebuilt := verts.map label
  have eqm (p : Edge) : p ∈ raw ↔ p ∈ rebuilt := by
    obtain ⟨u,v⟩ := p
    simp only [raw,rebuilt,verts,List.mem_filter,List.mem_map,beq_iff_eq,label]
    simpa [and_assoc] using member r g i u v
  have hraw : raw.Nodup := (edgeList_distinct r g).sublist List.filter_sublist
  have hverts : verts.Nodup := (List.nodup_range.sublist List.filter_sublist).sublist List.filter_sublist
  have hreb : rebuilt.Nodup := by
    have inj (x y : Nat) (hx : x∈verts) (hy : y∈verts) (e : label x=label y) : x=y := by
      have small {a : Nat} (ha : a∈verts) : a<256 :=
        List.mem_range.mp (List.mem_filter.mp (List.mem_filter.mp ha).1).1
      have t := congrArg (fun a : Edge => a.1.val) e
      simpa [label,val_vtx x (small hx),val_vtx y (small hy)] using t
    apply List.pairwise_map.mpr
    exact hverts.imp_of_mem (fun hx hy hxy he => hxy (inj _ _ hx hy he))
  have hlen : raw.length = rebuilt.length := Nat.le_antisymm
    (Q8Slices.nodup_length_le _ _ hraw (fun {p} => (eqm p).mp))
    (Q8Slices.nodup_length_le _ _ hreb (fun {p} => (eqm p).mpr))
  have dirlen : directionCount r i.val = raw.length := by
    unfold directionCount raw
    rw [List.count_eq_countP,List.countP_eq_length_filter,List.filter_map,List.length_map]; rfl
  simpa [dirlen,rebuilt,verts,colCount] using hlen.symm

#print axioms same_count
theorem from_profile_A (r : Rows) (g : CubeSubgraph r) (hp : descending r = A) :
    isA (fromRows r) := by
  let cs := fun i : Ax => directionCount r i.val
  let axes := List.finRange 8
  let heavies := axes.filter fun i => cs i == 88
  have perm := descending_perm r
  rw [hp] at perm
  have one : heavies.length = 1 := by
    have h := (perm.filter (fun n => n == 88)).length_eq
    rw [List.filter_map,List.length_map] at h
    exact h.symm
  have singleton : ∃ h : Ax, heavies = [h] := by
    cases t : heavies with
    | nil => simp [t] at one
    | cons h xs =>
      cases xs with
      | nil => exact ⟨h,rfl⟩
      | cons _ _ => simp [t] at one
  obtain ⟨h,hs⟩ := singleton
  refine ⟨h,?_⟩
  intro i; rw [same_count r g]
  have memax : i∈axes := List.mem_ofFn.mpr ⟨i,rfl⟩
  have inH : i∈heavies ↔ cs i=88 := by simp [heavies,memax]
  by_cases ei : i=h
  · simp [ei] at *
    exact (inH.mp (by simp [hs]))
  · simp [ei]
    have ne : cs i ≠ 88 := fun eq => ei (by have mem := inH.mpr eq; simpa [hs] using mem)
    have m := count_mem_descending r i
    simp [hp,A] at m
    exact m.resolve_left ne

theorem rows_exclusion (r : Rows) (g : CubeSubgraph r) (w : Graph)
    (hh : Q8ProfileCertificate.FamilyMatch w (fromRows r))
    (odd : crossings (col w) ≠ 7) : descending r ≠ A := by
  intro hp
  exact Q8ProfileCertificate.no_A_from_families w (fromRows r) hh odd (from_profile_A r g hp)

#print axioms from_profile_A
#print axioms rows_exclusion
end Q8RowsProfile
