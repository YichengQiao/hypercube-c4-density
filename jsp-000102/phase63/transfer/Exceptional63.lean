import Transfer63
import MaskBridge63
import Full62

namespace Exceptional63
open Transfer63 LocalCaps63
set_option maxRecDepth 40000
set_option maxHeartbeats 12000000

def mask2613 : Nat := 0x1802bd44db20810718e20044002e817
def shift (r : Fin 4) := [7,20,18,1][r.val]!
def permAxis (i : Nat) := [0,4,1,2,3][i]!
/-- Vertex embedding from the normalized five-cube into the base of physical Q8. -/
def vertex (r : Fin 4) (x : Nat) :=
  32*r.val+((shift r) ^^^ (((List.range 5).map fun i=>
    if x.testBit i then 2^(permAxis i) else 0).sum))
def slot (r : Fin 4) (e : Nat) : Slot :=
  let ends:=MaskBridge63.ends e
  (min (vertex r ends.1) (vertex r ends.2),permAxis (e/16))
def edge (r : Fin 4) : Position→Nat
  |.lower e=>let s:=slot r e;8*s.1+s.2
  |.upper e=>let s:=slot r e;8*(s.1+128)+s.2
  |.cross x=>8*vertex r x+7
def bottom (g : Graph) (r : Fin 4) : Mask := fun e=>g (edge r (.lower e))
def top (g : Graph) (r : Fin 4) : Mask := fun e=>g (edge r (.upper e))
def localFaces := gluedFaces MaskBridge63.ids MaskBridge63.faces MaskBridge63.ends

private def radix : Nat → List Slot → List Slot
  |0,s=>s
  |k+1,s=>let bit:=fun p : Slot=>(8*p.1+p.2).testBit k
          radix k (s.filter bit)++radix k (s.filter (fun p=> !bit p))
private theorem radixPerm (k : Nat) (s : List Slot) : (radix k s).Perm s := by
  induction k generalizing s with
  |zero=>exact .rfl
  |succ k ih=>exact ((ih _).append (ih _)).trans (List.filter_append_perm _ _)
private def sortSlots := radix 10
private theorem sortEqual (r : Fin 4) :
    sortSlots (MaskBridge63.ids.map (slot r))=sortSlots (faceSlots r.val) := by decide +revert +kernel
private theorem permuted (r : Fin 4) : (MaskBridge63.ids.map (slot r)).Perm (faceSlots r.val) := by
  have l: (sortSlots (MaskBridge63.ids.map (slot r))).Perm (MaskBridge63.ids.map (slot r)) := radixPerm _ _
  have h: (sortSlots (faceSlots r.val)).Perm (faceSlots r.val) := radixPerm _ _
  rw [sortEqual] at l;exact l.symm.trans h
theorem countCell (g : Graph) (r : Fin 4) :
    pairCount MaskBridge63.ids (bottom g r) (top g r)=tot (faceSlots r.val) (copies g) := by
  have t:=permTotal _ _ (permuted r) (copies g)
  simpa only [pairCount,tot,List.map_map,Function.comp_def,bottom,top,edge,copies] using t

private def within : Position→Bool
  |.cross x=>decide (x<32)
  |.lower e |.upper e=>decide (e<80)
private theorem finiteDomain : localFaces.all (fun f=>f.all within)=true := by decide +kernel
private theorem holeTransport (r : Fin 4) (x : Fin 32) :
    vertex r x.val<128 ∧ mask2613.testBit (vertex r x.val)=MaskBridge63.hole x.val := by
  decide +revert +kernel

/-- An explicit geometric witness derived from the four sparse physical edge addresses.
For a coordinate face the least lower endpoint is its base; the two axes are the
minimum and maximum residues modulo eight. We check the four true corners by membership. -/
private def base (f : List Nat) := f.foldl (fun v e=>min v (e/8)) 256
private def loAxis (f : List Nat) : Full62.Axis :=
  ⟨(f.foldl (fun v e=>min v (e%8)) 8)%8,Nat.mod_lt _ (by decide)⟩
private def hiAxis (f : List Nat) : Full62.Axis :=
  ⟨(f.foldl (fun v e=>max v (e%8)) 0)%8,Nat.mod_lt _ (by decide)⟩
private def corners (f : List Nat) :=
  let x:=base f;let i:=loAxis f;let j:=hiAxis f
  [Full62.addr x i,Full62.addr x j,Full62.addr (Full62.step x i) j,Full62.addr (Full62.step x j) i]
private def geometric (f : List Nat) : Bool :=
  decide (base f<256) && decide (loAxis f≠hiAxis f) && (corners f).all f.contains
private theorem squareImages (r : Fin 4) :
    localFaces.all (fun f=>geometric (f.map (edge r)))=true := by decide +revert +kernel

/-- It suffices that the actual heavy-direction edges include every prescribed
nonhole. Extra vertical edges in holes may be deleted when passing to the local graph. -/
def containsCrossings (g : Graph) : Prop :=
  ∀ x<128, mask2613.testBit x=false → g (8*x+7)=true

theorem gluedFree (g : Graph) (sq : Full62.free g) (keep : containsCrossings g) (r : Fin 4) :
    ∀ f∈localFaces, ∃ s∈f,selected (bottom g r) (top g r) MaskBridge63.hole s=false := by
  intro f hf
  apply Classical.byContradiction
  intro absent
  have live (s : Position) (hs : s∈f) : g (edge r s)=true := by
    have h : selected (bottom g r) (top g r) MaskBridge63.hole s=true := by
      cases u:selected (bottom g r) (top g r) MaskBridge63.hole s with
      |true=>rfl
      |false=>exact False.elim (absent ⟨s,hs,u⟩)
    cases s with
    |lower e=>exact h
    |upper e=>exact h
    |cross x=>
      have small:=List.all_eq_true.mp (List.all_eq_true.mp finiteDomain f hf) (.cross x) hs
      have bound : x<32:=of_decide_eq_true small
      have facts:=holeTransport r ⟨x,bound⟩
      apply keep _ facts.1
      rw [facts.2];simpa [selected] using h
  let t:=f.map (edge r)
  have ok : geometric t=true := List.all_eq_true.mp (squareImages r) f hf
  simp only [geometric,Bool.and_eq_true,decide_eq_true_eq] at ok
  have all (e : Nat) (he : e∈corners t) : g e=true := by
    have mem:=List.all_eq_true.mp ok.2 e he
    have ev:e∈t:=List.contains_iff_mem.mp mem
    obtain ⟨s,hs,hse⟩:=List.mem_map.mp ev
    exact hse ▸ live s hs
  exact sq _ ok.1.1 _ _ ok.1.2
    ⟨all _ (by simp [corners]),all _ (by simp [corners]),all _ (by simp [corners]),all _ (by simp [corners])⟩

theorem cellCap (g : Graph) (sq : Full62.free g) (keep : containsCrossings g) (r : Fin 4) :
    tot (faceSlots r.val) (copies g)≤106 := by
  rw [←countCell g r]
  exact MaskBridge63.max106 _ _ (gluedFree g sq keep r)

/-- In the physical eight-cube the canonical 40-hole chart 2613 is incompatible
with 85 actual retained edges in each of the first five light directions. -/
theorem excludes (g : Graph) (sq : Full62.free g) (keep : containsCrossings g)
    (axes85 : ∀ k∈List.range 5,tot (directionSlots k) (copies g)=85) : False := by
  obtain ⟨r,hr,lower⟩:=requiredCell g axes85
  have small:=List.mem_range.mp hr
  have upper:=cellCap g sq keep ⟨r,small⟩
  change tot (faceSlots r) (copies g)≤106 at upper
  omega
#print axioms countCell
#print axioms gluedFree
#print axioms cellCap
#print axioms excludes
end Exceptional63
