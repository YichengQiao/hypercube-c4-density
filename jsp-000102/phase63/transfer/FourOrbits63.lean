import Orbit63

namespace FourOrbits63
open LocalCaps63 Transfer63 Exceptional63 Orbit63
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000

/-- Recover the least base vertex and the two edge directions of a concrete square. -/
private def base (ls : List Nat) := ls.foldl (fun x e=>min x (e/8)) 256
private def axis (ls : List Nat) (high : Bool) : Full62.Axis :=
  let n:=ls.foldl (fun v e=>if high then max v (e%8) else min v (e%8)) (if high then 0 else 8)
  ⟨n%8,Nat.mod_lt _ (by decide)⟩
private def corners (ls : List Nat) :=
  let x:=base ls;let i:=axis ls false;let j:=axis ls true
  [Full62.addr x i,Full62.addr x j,Full62.addr (Full62.step x i) j, Full62.addr (Full62.step x j) i]
private def geometry (ls : List Nat) :=
  decide (base ls<256) && decide (axis ls false≠axis ls true) && (corners ls).all ls.contains

private theorem squares (r : Fin 4) :
    localFaces.all (fun f=>geometry (f.map (edge r)))=true := by decide +revert +kernel

private def bounded : Position→Bool
  | .cross x=>decide (x<32)
  | _=>true
private theorem crossingDomain : localFaces.all (fun f=>f.all bounded)=true := by decide +kernel

/-- Crossings outside the proposed holes must physically be retained. The proposed
mask can independently vary between the four cells. -/
def Keeps (g : Graph) (r : Fin 4) (holes : Mask) : Prop :=
  ∀ x<32, holes x=false → g (edge r (.cross x))=true

theorem glued (g : Graph) (free : Full62.free g) (r : Fin 4) (holes : Mask)
    (keep : Keeps g r holes) : Good holes (bottom g r) (top g r) := by
  intro f hf
  apply Classical.byContradiction
  intro absent
  have live (s : Position) (hs : s∈f) : g (edge r s)=true := by
    have h : selected (bottom g r) (top g r) holes s=true := by
      cases v:selected (bottom g r) (top g r) holes s with
      | true=>rfl
      | false=>exact False.elim (absent ⟨s,hs,v⟩)
    cases s with
    | lower e=>exact h
    | upper e=>exact h
    | cross x=>
      have small:=List.all_eq_true.mp (List.all_eq_true.mp crossingDomain f hf) (.cross x) hs
      apply keep _ (of_decide_eq_true small)
      simpa [selected] using h
  let t:=f.map (edge r)
  have ok : geometry t=true := List.all_eq_true.mp (squares r) f hf
  simp only [geometry,Bool.and_eq_true,decide_eq_true_eq] at ok
  have all (e : Nat) (he : e∈corners t) : g e=true := by
    have mem:=List.contains_iff_mem.mp (List.all_eq_true.mp ok.2 e he)
    obtain ⟨s,hs,hse⟩:=List.mem_map.mp mem
    exact hse ▸ live s hs
  exact free _ ok.1.1 _ _ ok.1.2
    ⟨all _ (by simp [corners]),all _ (by simp [corners]),all _ (by simp [corners]),all _ (by simp [corners])⟩

/-- No direction-by-direction prescribed totals are needed for this combined bound. -/
theorem fiveDirectionsAtMost424 (g : Graph) (free : Full62.free g) (holes : Fin 4→Mask)
    (member : ∀r,InOrbit (holes r)) (keep : ∀r,Keeps g r (holes r)) :
    tot (List.range 5) (fun k=>tot (directionSlots k) (copies g)) ≤ 424 := by
  have localCap (r : Nat) (hr : r∈List.range 4) : tot (faceSlots r) (copies g)≤106 := by
    let rr : Fin 4:=⟨r,List.mem_range.mp hr⟩
    have bound:=cap (member rr) _ _ (glued g free rr _ (keep rr))
    rwa [countCell] at bound
  have up:=totalLe (List.range 4) _ (fun _=>106) localCap
  rw [totalConst,List.length_range] at up
  rw [physicalSplit]
  exact up

/-- Simultaneous independent orbit choices. -/
theorem excludes (g : Graph) (free : Full62.free g) (holes : Fin 4→Mask)
    (member : ∀r,InOrbit (holes r)) (keep : ∀r,Keeps g r (holes r))
    (axes85 : ∀ k∈List.range 5,tot (directionSlots k) (copies g)=85) : False := by
  obtain ⟨r,hr,hit⟩:=requiredCell g axes85
  let rr : Fin 4:=⟨r,List.mem_range.mp hr⟩
  have bound:=cap (member rr) _ _ (glued g free rr _ (keep rr))
  rw [countCell] at bound
  change tot (faceSlots r) (copies g)≤106 at bound
  omega

#print axioms glued
#print axioms fiveDirectionsAtMost424
#print axioms excludes
end FourOrbits63
