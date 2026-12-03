import Bridge
import Excludes491
namespace Physical57.Row491.Atlas
open Row353
set_option maxRecDepth 200000
set_option maxHeartbeats 5000000


def permAxis (i : Nat) := [7, 5, 6, 3, 0, 1, 4, 2][i]?.getD 8
def mvFormula (v : Nat) := let a := v ^^^ 33
  (((a >>> 4) &&& 1)*1)+(((a >>> 5) &&& 1)*2)+(((a >>> 7) &&& 1)*4)+(((a >>> 3) &&& 1)*8)+(((a >>> 6) &&& 1)*16)+(((a >>> 1) &&& 1)*32)+(((a >>> 2) &&& 1)*64)+(((a >>> 0) &&& 1)*128)
def mv (v : Nat) := (0x7dfd5ddd3dbd1d9d75f555d535b515957cfc5cdc3cbc1c9c74f454d434b414947fff5fdf3fbf1f9f77f757d737b717977efe5ede3ebe1e9e76f656d636b616966ded4dcd2dad0d8d65e545c525a505856cec4ccc2cac0c8c64e444c424a404846fef4fcf2faf0f8f67e747c727a707876eee4ece2eae0e8e66e646c626a6068679f959d939b9199971f151d131b1119178f858d838b8189870f050d030b010907bfb5bdb3bbb1b9b73f353d333b313937afa5ada3aba1a9a72f252d232b2129269e949c929a9098961e141c121a1018168e848c828a8088860e040c020a000806beb4bcb2bab0b8b63e343c323a303836aea4aca2aaa0a8a62e242c222a20282 >>> (8*v)) &&& 255
theorem mv_formula : ∀ v : Fin 256, mv v.val=mvFormula v.val := by decide +kernel
def edgeImage (e : Nat) := let v := e/8; let i := e%8
  8 * min (mv v) (mv (v ^^^ (2^i))) + permAxis i
def imAxes (f : Face) := (permAxis (f.1%8),permAxis (f.2.1%8))
def hi (f : Face) := max (imAxes f).1 (imAxes f).2
def lo (f : Face) := min (imAxes f).1 (imAxes f).2
def base (f : Face) := mv (f.1/8) &&& (255-2^(hi f)-2^(lo f))
def makeFace (i j x : Nat) : Face := (8*x+i,8*x+j,8*(x+2^i)+j,8*(x+2^j)+i)
def imFace (f : Face) := makeFace (hi f) (lo f) (base f)

private def bins : Nat → List Nat → List Nat
  | 0,l => l
  | _+1,[] => []
  | _+1,[a] => [a]
  | n+1,a::b::t =>
    let q := a::b::t
    bins n (q.filter fun x => x.testBit n) ++ bins n (q.filter fun x => !(x.testBit n))

private theorem bins_perm (n : Nat) (l : List Nat) : (bins n l).Perm l := by
  induction n generalizing l with
  | zero => exact List.Perm.refl _
  | succ n ih =>
    cases l with
    | nil => exact List.Perm.refl _
    | cons a l =>
      cases l with
      | nil => exact List.Perm.refl _
      | cons b l => exact ((ih _).append (ih _)).trans (List.filter_append_perm _ _)

private def dirEdges (i : Nat) := (List.range 256).filterMap fun x =>
  if x.testBit i then none else some (8*x+i)
private theorem permFlat {xs : List α} {f g : α → List β}
    (h : ∀a∈xs,(f a).Perm (g a)) : (xs.flatMap f).Perm (xs.flatMap g) := by
  induction xs with
  | nil => exact .rfl
  | cons a xs ih => exact (h a (by simp)).append (ih (fun x hx => h x (by simp [hx])))
private theorem dirBlock (i : Fin 8) :
    bins 11 ((dirEdges i.val).map edgeImage)=bins 11 (dirEdges (permAxis i.val)) := by
  revert i
  decide +kernel
private theorem mapped_edges : (physicalEdges.map edgeImage).Perm physicalEdges := by
  have block (i : Nat) (hi : i ∈ List.range 8) :
      ((dirEdges i).map edgeImage).Perm (dirEdges (permAxis i)) :=
    (bins_perm 11 _).symm.trans ((dirBlock ⟨i,List.mem_range.mp hi⟩) ▸ (bins_perm 11 _))
  have perm : ((List.range 8).map permAxis).Perm (List.range 8) := by decide +kernel
  have hs := (perm.flatMap_right (f:=dirEdges))
  change ((List.range 8).flatMap dirEdges |>.map edgeImage).Perm ((List.range 8).flatMap dirEdges)
  rw [List.map_flatMap]
  exact (permFlat block).trans (by simpa [List.flatMap_map, Function.comp_def] using hs)
private theorem mapped_sides : faces.all (fun f => decide (
    hi f<8 ∧ lo f<hi f ∧ base f<256 ∧ ((base f).testBit (hi f) || (base f).testBit (lo f))=false ∧
    ((sides f).map edgeImage).Perm (sides (imFace f))))=true := by decide +kernel
theorem face_of_xyz (i j x : Nat) (hi8 : i<8) (hji : j<i) (hx : x<256)
    (bits : (x.testBit i || x.testBit j)=false) : makeFace i j x ∈ faces := by
  unfold faces
  apply List.mem_flatMap.mpr
  refine ⟨i,List.mem_range.mpr hi8,?_⟩
  apply List.mem_flatMap.mpr
  refine ⟨j,List.mem_range.mpr hji,?_⟩
  exact List.mem_filterMap.mpr ⟨x,List.mem_range.mpr hx,by simp [bits,makeFace]⟩

theorem checkedRelabel : PhysicalRelabel edgeImage := by
  refine ⟨mapped_edges,?_⟩
  intro f hf
  have h := of_decide_eq_true ((List.all_eq_true.mp mapped_sides) f hf)
  exact ⟨imFace f,face_of_xyz _ _ _ h.1 h.2.1 h.2.2.1 h.2.2.2.1,h.2.2.2.2⟩

def canonicalWords := [3, 5, 9, 18, 20, 34, 36, 40, 66, 68, 72, 129, 136, 144, 1160, 2065, 2066, 2068, 2096, 2128, 2177, 2178, 6276, 6304, 6336, 32801, 32802, 32804, 32816, 32833, 32834, 32836, 32848, 33801, 33802, 33816, 33832, 33864, 34821, 34822, 34849, 34850, 34881, 34882, 36876, 36904, 36936, 38917, 38918, 38945, 38946, 38977, 38978]
def faceWord (f : Face) := (f.1/8)*256+2^(f.1%8)+2^(f.2.1%8)
def canonicalSyndrome (g : Graph) := ∀f∈faces, (!(odd g f))=canonicalWords.contains (faceWord f)

theorem canonicalImage : faces.all (fun f =>
   odd Physical57.Row491.t f == canonicalWords.contains (faceWord (imFace f)))=true := by decide +kernel

private def foldOdd {α : Type} (g : α → Bool) (l : List α) :=
    l.foldr (fun x s => xor (g x) s) false
private theorem xorSwitch : ∀x y z : Bool, xor x (xor y z)=xor y (xor x z) := by decide
private theorem oddPerm {α : Type} (g : α → Bool) {l r : List α} (hp : l.Perm r) :
    foldOdd g l=foldOdd g r := by
  induction hp with
  | nil => rfl
  | cons a _ ih => exact congrArg (xor (g a)) ih
  | swap a b l => exact xorSwitch _ _ _
  | trans _ _ ih hj => exact ih.trans hj
private theorem odd4 : ∀a b c d : Bool, xor a (xor b (xor c (xor d false))) = xor (xor a b) (xor c d) := by decide
theorem image_odd (g : Graph) (f : Face) (hf : f∈faces) :
    odd (pull edgeImage g) f = odd g (imFace f) := by
  have h := of_decide_eq_true ((List.all_eq_true.mp mapped_sides) f hf)
  have a := oddPerm g (h.2.2.2.2)
  change xor _ (xor _ (xor _ (xor _ false)))=xor _ (xor _ (xor _ (xor _ false))) at a
  simpa only [odd4] using a

theorem canonicalPull (g : Graph) (hs : canonicalSyndrome g) : ∀f∈faces, (!(odd (pull edgeImage g) f))=odd Physical57.Row491.t f := by
  intro f hf
  have h := of_decide_eq_true ((List.all_eq_true.mp mapped_sides) f hf)
  have valid := face_of_xyz _ _ _ h.1 h.2.1 h.2.2.1 h.2.2.2.1
  rw [image_odd g f hf,hs (imFace f) valid]
  exact (beq_iff_eq.mp ((List.all_eq_true.mp canonicalImage) f hf)).symm

end Physical57.Row491.Atlas

namespace Physical57.Row491
private theorem sameFull (g : Row353.Graph) (f : Row353.Face) :
    Row353.full g f=false ↔ Wedge56.full g f=0 := by
  rcases f with ⟨a,b,c,d⟩
  cases ha:g a <;> cases hb:g b <;> cases hc:g c <;> cases hd:g d <;>
    simp [Row353.full,Row353.sides,Wedge56.full,ha,hb,hc,hd]

private theorem transferFull (m : Nat→Nat) (hm : Row353.PhysicalRelabel m)
    (g : Wedge56.Graph) (hc : ∀f∈Wedge56.faces,Wedge56.full g f=0) :
    ∀f∈Wedge56.faces,Wedge56.full (Row353.pull m g) f=0 := by
  have h : Row353.SquareFree g := fun f hf => (sameFull g f).mpr (hc f hf)
  exact fun f hf => (sameFull _ f).mp (Row353.relabel_clean g m hm h f hf)

/-- Exclusion in the explicitly normalized 53-square physical chart. -/
theorem canonical_excludes (g : Wedge56.Graph) (he : Wedge56.countEdges g=683)
    (hf : ∀f∈Wedge56.faces,Wedge56.full g f=0) : ¬Atlas.canonicalSyndrome g := by
  intro hc
  have hd : Wedge56.countEdges (Row353.pull Atlas.edgeImage g)=683 :=
    (Row353.relabel_count g Atlas.edgeImage Atlas.checkedRelabel).trans he
  apply excludes _ hd (transferFull _ Atlas.checkedRelabel _ hf)
  intro f hmem
  have a:=Atlas.canonicalPull g hc f hmem
  rcases f with ⟨u,v,y,z⟩
  change Row353.odd (Row353.pull Atlas.edgeImage g) (u,v,y,z) = !(Row353.odd t (u,v,y,z))
  cases h: Row353.odd t (u,v,y,z) <;> simp_all

/-- The same exclusion on the full physical orbit. -/
theorem canonical_orbit_excludes (g : Wedge56.Graph) (he : Wedge56.countEdges g=683)
    (hf : ∀f∈Wedge56.faces,Wedge56.full g f=0) {m : Nat→Nat} (hm : Row353.PhysicalRelabel m) :
    ¬Atlas.canonicalSyndrome (Row353.pull m g) :=
  canonical_excludes _ ((Row353.relabel_count g m hm).trans he) (transferFull _ hm _ hf)

#print axioms Atlas.checkedRelabel
#print axioms Atlas.canonicalPull
#print axioms canonical_excludes
#print axioms canonical_orbit_excludes
end Physical57.Row491
