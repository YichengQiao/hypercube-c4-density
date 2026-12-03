import Physical66

namespace Normalize66
open Full62 Physical66 Geometry66 Transfer63
set_option maxHeartbeats 8000000

/-- Interchange the proposed heavy axis and the high bit. This is its own inverse. -/
def axis (h i : Axis) : Axis := if i=7 then h else if i=h then 7 else i
def vertexSwap (h : Axis) (x : Nat) : Nat :=
  if x.testBit h.val == x.testBit 7 then x else x ^^^ (2^h.val ||| 128)
def graph (g : Full62.Graph) (h : Axis) : Full62.Graph := fun e=>
  on g (vertexSwap h (e/8)) (axis h ⟨e%8,Nat.mod_lt _ (by decide)⟩)
private theorem addresses : ∀ h i : Axis, ∀ x : Fin 256,
  addr (vertexSwap h ((addr x.val i)/8)) (axis h ⟨(addr x.val i)%8,Nat.mod_lt _ (by decide)⟩) =
    addr (vertexSwap h x.val) (axis h i) := by native_decide
theorem edge (g : Full62.Graph) (h : Axis) (x : Nat) (hx : x<256) (i : Axis) :
    on (graph g h) x i = on g (vertexSwap h x) (axis h i) :=
  congrArg g (addresses h i ⟨x,hx⟩)
private theorem geometry : ∀h i : Axis,∀x : Fin 256,vertexSwap h x.val<256 ∧ step x.val i<256 ∧
    vertexSwap h (step x.val i)=step (vertexSwap h x.val) (axis h i) := by native_decide
private theorem inj (h i j : Axis) : axis h i=axis h j → i=j := by decide +revert +kernel
theorem squares (g : Full62.Graph) (h : Axis) (sq : free g) : free (graph g h) := by
  intro x hx i j ne four
  have pi:=geometry h i ⟨x,hx⟩
  have pj:=geometry h j ⟨x,hx⟩
  apply sq (vertexSwap h x) pi.1 (axis h i) (axis h j) (fun eq=>ne (inj _ _ _ eq))
  simpa only [edge g h x hx,edge g h (step x i) pi.2.1,edge g h (step x j) pj.2.1,pi.2.2,pj.2.2] using four
private def column (i : Axis) := (List.range 256).filter (fun x=> !x.testBit i.val)
private theorem mapped (h i : Axis) : ((column i).map (vertexSwap h)).Perm (column (axis h i)) := by native_decide +revert
theorem counts (g : Full62.Graph) (h i : Axis) : direction (graph g h) i=direction g (axis h i) := by
  change tot (column i) _ = tot (column (axis h i)) _
  calc _ = tot (column i) (fun x=>(on g (vertexSwap h x) (axis h i)).toNat) := by
              apply congrArg List.sum;apply List.map_congr_left;intro x hx
              rw [edge _ _ x (List.mem_range.mp (List.mem_filter.mp hx).1)]
       _ = _ := by
              have q:=permTotal _ _ (mapped h i) (fun x=>(on g x (axis h i)).toNat)
              simpa only [tot,List.map_map,Function.comp_def] using q

/-- The seven-bit address is read after swapping h and 7 in the physical eight-bit word. -/
theorem arbitraryHeavy (g : Full62.Graph) (sq : free g) (h : Axis) (heavy : direction g h=88)
    (lights : ∀i : Axis,i≠h → direction g i=85) (a : W) (nz : a.val≠0) (b : Bool) :
    ∃x∈V,on g (vertexSwap h x) h=false ∧ side a x=b := by
  have seven : axis h 7=h := by simp [axis]
  have ls (i : I) : axis h (ambient i)≠h := by
    intro eq
    have z:=congrArg Fin.val (inj h _ _ (eq.trans seven.symm))
    change i.val=7 at z;omega
  obtain ⟨x,hx,m,s⟩:=fullAffineSpan (graph g h) (squares g h sq) ((counts _ _ _).trans (seven ▸ heavy))
    (fun i=>(counts _ _ _).trans (lights _ (ls i))) a nz b
  have bound:=Geometry66.vertex x hx
  have ex:=edge g h x (by omega) 7
  simp only [H,Bool.not_eq_true',ex,seven] at m
  exact ⟨x,hx,m,s⟩
#print axioms edge
#print axioms squares
#print axioms counts
#print axioms arbitraryHeavy
end Normalize66
