import Bridge
namespace Row353
namespace Orbit
set_option maxRecDepth 200000
set_option maxHeartbeats 5000000

/-- Input bit j of the image comes from old bit [1,3,4,6,7,5,2,0][j].
    Old vertex 64 maps to 0. -/
def permAxis (i : Nat) := [7,0,6,1,2,5,3,4][i]?.getD 8
def mvFormula (v : Nat) := let a := v ^^^ 64
  ((a &&& 1)*128) + ((a >>> 1) &&& 1) + (((a >>> 2) &&& 1)*64) + (((a >>> 3) &&& 1)*2) +
  (((a >>> 4) &&& 1)*4) + (((a >>> 5) &&& 1)*32) + (((a >>> 6) &&& 1)*8) + (((a >>> 7) &&& 1)*16)
def mv (v : Nat) := (0xf777f676b737b636f575f474b535b434f373f272b333b232f171f070b131b030d757d65697179616d555d45495159414d353d25293139212d151d05091119010ff7ffe7ebf3fbe3efd7dfc7cbd3dbc3cfb7bfa7abb3bba3af979f878b939b838df5fde5e9f1f9e1edd5ddc5c9d1d9c1cdb5bda5a9b1b9a1ad959d85899199818e767e666a727a626e565e464a525a424e363e262a323a222e161e060a121a020c747c64687078606c545c44485058404c343c24283038202c141c04081018000ef6fee6eaf2fae2eed6dec6cad2dac2ceb6bea6aab2baa2ae969e868a929a828cf4fce4e8f0f8e0ecd4dcc4c8d0d8c0ccb4bca4a8b0b8a0ac949c84889098808 >>> (8*v)) &&& 255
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

def canonicalWords := [3,5,9,18,20,24,34,36,40,66,68,129,400,656,672,704,1168,1184,1216,
  16393,16394,16396,16408,16424,16520,32792,32801,32808,32833,32840,33042,33044,33048,
  33072,33104,33297,33300,33304,33313,33316,33320,33345,33348,33352,33809,33810,33816,
  33825,33826,33832,33857,33858,33864]
def faceWord (f : Face) := (f.1/8)*256+2^(f.1%8)+2^(f.2.1%8)
def canonicalSyndrome (g : Graph) := ∀f∈faces, (!(odd g f))=canonicalWords.contains (faceWord f)

theorem canonicalImage : faces.all (fun f =>
   odd switched f == canonicalWords.contains (faceWord (imFace f)))=true := by decide +kernel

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

theorem canonicalPull (g : Graph) (hs : canonicalSyndrome g) : hasSyndrome (pull edgeImage g) := by
  intro f hf
  have h := of_decide_eq_true ((List.all_eq_true.mp mapped_sides) f hf)
  have valid := face_of_xyz _ _ _ h.1 h.2.1 h.2.2.1 h.2.2.2.1
  rw [image_odd g f hf,hs (imFace f) valid]
  exact (beq_iff_eq.mp ((List.all_eq_true.mp canonicalImage) f hf)).symm

#print axioms checkedRelabel
#print axioms canonicalPull
end Orbit
end Row353

