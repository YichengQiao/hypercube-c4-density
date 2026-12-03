import Four68
namespace Slices68
open Shore67 Facet67
open Transfer63 (tot totalLe flatTotal totalSwap totalConst)

abbrev Mask := Fin 64
abbrev Axis := Fin 6
abbrev Slot := V × Axis
def varying (m : Mask) := (List.finRange 6).filter (fun i=>m.val.testBit i.val)
def bases (m : Mask) := (List.finRange 64).filter (fun x=>x.val &&& m.val == 0)
def tag (m : Mask) (x : V) : V := ⟨(x.val &&& (63-m.val)) % 64,by omega⟩
def vertices (m : Mask) (b : V) := (List.finRange 64).filter (fun x=>tag m x==b)
def pack (H : V→Bool) : List V → Nat
  | [] => 0
  | x::xs => (H x).toNat+2*pack H xs
def holeWord (H : V→Bool) (m : Mask) (b : V) := pack H (vertices m b)
def slots (m : Mask) := (varying m).flatMap fun a=>(sites 0).map (fun x=>(x,a))
def cell (m : Mask) (b : V) := (slots m).filter (fun z=>tag m z.1==b)
def edges (G : Layers) (m : Mask) (b : V) := tot (cell m b) (Four68.copies G)

private theorem filterSum (l : List α) (p : α→Bool) (f : α→Nat) :
    tot (l.filter p) f = tot l (fun x=>if p x then f x else 0) := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    cases h:p x <;> simp [tot,h] at ih ⊢ <;> omega

/-- Each genuine address belongs to exactly one slice. This identity involves
    only the six-bit coordinates, and is independent of any graph or table. -/
private theorem oneTag (m : Mask) (x : V) :
    ((bases m).filter (fun b=>tag m x==b))=[tag m x] := by native_decide +revert

private theorem priceTag (m : Mask) (x : V) (w : Nat) :
    tot (bases m) (fun b=>if tag m x==b then w else 0)=w := by
  rw [←filterSum (bases m) (fun b=>tag m x==b) (fun _=>w),oneTag]
  simp [tot]

theorem partition (G : Layers) (m : Mask) :
    tot (bases m) (edges G m)=tot (varying m) (Slots68.halfColumn G) := by
  have per (b : V) : edges G m b =
      tot (slots m) (fun z=>if tag m z.1==b then Four68.copies G z else 0) :=
    filterSum _ _ _
  simp only [funext per]
  rw [totalSwap]
  simp only [priceTag]
  unfold slots; rw [flatTotal]
  apply congrArg (tot (varying m));funext a
  change (((sites 0).map (fun x=>(x,a))).map (Four68.copies G)).sum=_
  simp only [List.map_map,Function.comp_def,Four68.copies,Slots68.halfColumn,Columns67.column]
  exact Columns67.sumAdd _ _ _

/-- The table entries are the explicit local input: an upper bound on the two
    induced horizontal layers at their actual hole word. The conclusion is the
    physical subset-of-directions test used by the native mask enumerator. -/
theorem project (G : Layers) (H : V→Bool) (m : Mask) (T : Nat→Nat→Nat)
    (cap : ∀ b∈bases m, edges G m b ≤ T (varying m).length (holeWord H m b)) :
    tot (varying m) (Slots68.halfColumn G) ≤
    tot (bases m) (fun b=>T (varying m).length (holeWord H m b)) := by
  rw [←partition]
  exact totalLe _ _ _ cap

#print axioms partition
#print axioms project
end Slices68
