import Bridge
import Excludes401
namespace Physical57.Row401.Atlas
open Row353
set_option maxRecDepth 200000
set_option maxHeartbeats 5000000

-- A vertex is first XORed with 9. Its new bits read old positions [1, 4, 2, 7, 5, 6, 3, 0].
def permAxis (i : Nat) := [7, 0, 2, 6, 1, 4, 5, 3][i]?.getD 8
def mvFormula (v : Nat) := let a := v ^^^ 9
  (((a >>> 1) &&& 1)*1)+(((a >>> 4) &&& 1)*2)+(((a >>> 2) &&& 1)*4)+(((a >>> 7) &&& 1)*8)+(((a >>> 5) &&& 1)*16)+(((a >>> 6) &&& 1)*32)+(((a >>> 3) &&& 1)*64)+(((a >>> 0) &&& 1)*128)
def mv (v : Nat) := (0x3fbf3ebe3bbb3aba7fff7efe7bfb7afa3dbd3cbc39b938b87dfd7cfc79f978f82faf2eae2bab2aaa6fef6eee6beb6aea2dad2cac29a928a86ded6cec69e968e81f9f1e9e1b9b1a9a5fdf5ede5bdb5ada1d9d1c9c199918985ddd5cdc59d958d80f8f0e8e0b8b0a8a4fcf4ece4bcb4aca0d8d0c8c098908884dcd4ccc49c948c837b736b633b332b277f776f673f372f235b534b431b130b075f574f471f170f027a726a623a322a267e766e663e362e225a524a421a120a065e564e461e160e0179716961393129257d756d653d352d2159514941191109055d554d451d150d0078706860383028247c746c643c342c2058504840181008045c544c441c140c0 >>> (8*v)) &&& 255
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

def canonicalWords := [3,5,9,18,20,24,34,36,40,66,68,129,1168,1184,1216,2192,2208,2240,16393,16394,16396,16408,16424,16513,16520,32785,32786,32801,32802,32834,33809,33810,33816,33825,33826,33832,33857,33858,33864,34833,34834,34836,34849,34850,34852,34881,34882,34884,49155,49157,49161,49169,49185]
def faceWord (f : Face) := (f.1/8)*256+2^(f.1%8)+2^(f.2.1%8)
def canonicalSyndrome (g : Graph) := ∀f∈faces, (!(odd g f))=canonicalWords.contains (faceWord f)

theorem canonicalImage : faces.all (fun f =>
   odd Physical57.Row401.t f == canonicalWords.contains (faceWord (imFace f)))=true := by decide +kernel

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

theorem canonicalPull (g : Graph) (hs : canonicalSyndrome g) : ∀f∈faces, (!(odd (pull edgeImage g) f))=odd Physical57.Row401.t f := by
  intro f hf
  have h := of_decide_eq_true ((List.all_eq_true.mp mapped_sides) f hf)
  have valid := face_of_xyz _ _ _ h.1 h.2.1 h.2.2.1 h.2.2.2.1
  rw [image_odd g f hf,hs (imFace f) valid]
  exact (beq_iff_eq.mp ((List.all_eq_true.mp canonicalImage) f hf)).symm

end Physical57.Row401.Atlas

namespace Physical57.Row401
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
end Physical57.Row401
