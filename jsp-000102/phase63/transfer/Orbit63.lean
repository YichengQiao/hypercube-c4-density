import Exceptional63

namespace Orbit63
open LocalCaps63 Transfer63 Exceptional63
set_option maxRecDepth 100000
set_option maxHeartbeats 15000000

/-- Adjacent coordinate swaps 0 through 3, and reflection in coordinate 0. -/
def moveVertex (k : Fin 5) (x : Nat) : Nat :=
  if k.val=4 then x ^^^ 1 else
  if x.testBit k.val = x.testBit (k.val+1) then x else x ^^^ (3 * 2^k.val)

def moveAxis (k : Fin 5) (d : Nat) :=
  if k.val=4 then d else if d=k.val then d+1 else if d=k.val+1 then k.val else d

def moveEdge (k : Fin 5) (e : Nat) : Nat :=
  let d:=e/16
  let a:=2^d
  let c:=e%16
  let x:=c%a+2*(c-c%a)
  let y:=min (moveVertex k x) (moveVertex k (x+a))
  let j:=moveAxis k d
  16*j+y%2^j+(y/2^(j+1))*2^j

def move (k : Fin 5) : Position→Position
  |.lower e=>.lower (moveEdge k e)
  |.upper e=>.upper (moveEdge k e)
  |.cross x=>.cross (moveVertex k x)

private def encode : Position→Nat
  |.lower e=>3*e
  |.upper e=>3*e+1
  |.cross x=>3*x+2

private theorem injective {x y : Position} (h : encode x=encode y) : x=y := by
  cases x <;> cases y <;> simp [encode] at * <;> omega

private def radix (key : α→Nat) : Nat→List α→List α
  | 0,s=>s
  | k+1,s=>if s.length<2 then s else
    let bit:=fun a=> (key a).testBit k
    radix key k (s.filter bit)++radix key k (s.filter fun a=> !(bit a))
private theorem radixPerm (key : α→Nat) (k : Nat) (s : List α) : (radix key k s).Perm s := by
  induction k generalizing s with
  | zero=>exact .rfl
  | succ k ih=>unfold radix;split
               · exact .rfl
               · exact ((ih _).append (ih _)).trans (List.filter_append_perm _ _)
private def normalized (f : List Position) := radix id 8 (f.map encode)
private def faceKey (f : List Nat) := f.foldl (fun t e=>256*t+e) 0
private def sortFaces (fs : List (List Position)) :=
  radix faceKey 32 (fs.map normalized)

private theorem catalogue (k : Fin 5) :
    sortFaces (localFaces.map (List.map (move k)))=sortFaces localFaces := by
  decide +revert +kernel
private theorem edgesSorted (k : Fin 5) :
    radix id 7 (MaskBridge63.ids.map (moveEdge k))=radix id 7 MaskBridge63.ids := by
  decide +revert +kernel
private theorem smallCross : localFaces.all (fun f=>f.all (fun
    | .cross x=>decide (x<32)
    | _=>true))=true := by decide +kernel
private theorem twice (k : Fin 5) (x : Fin 32) :
    moveVertex k (moveVertex k x.val)=x.val := by decide +revert +kernel

private theorem faceImage (k : Fin 5) (f : List Position) (hf : f∈localFaces) :
    ∃ j∈localFaces, ∀s∈j, s∈f.map (move k) := by
  have mem : normalized (f.map (move k)) ∈ sortFaces (localFaces.map (List.map (move k))) :=
    (radixPerm _ _ _).mem_iff.mpr (List.mem_map.mpr ⟨_,List.mem_map.mpr ⟨f,hf,rfl⟩,rfl⟩)
  rw [catalogue] at mem
  obtain ⟨j,hj,eq⟩:=List.mem_map.mp ((radixPerm _ _ _).mem_iff.mp mem)
  refine ⟨j,hj,?_⟩
  intro s hs
  have seen : encode s∈normalized j := (radixPerm _ _ _).mem_iff.mpr (List.mem_map.mpr ⟨s,hs,rfl⟩)
  rw [eq] at seen
  obtain ⟨t,ht,eq'⟩:=List.mem_map.mp ((radixPerm _ _ _).mem_iff.mp seen)
  exact injective eq' ▸ ht

private theorem countMove (k : Fin 5) (a b : Mask) :
    pairCount MaskBridge63.ids (a ∘ moveEdge k) (b ∘ moveEdge k)=pairCount MaskBridge63.ids a b := by
  have x:=radixPerm id 7 (MaskBridge63.ids.map (moveEdge k))
  have y:=radixPerm id 7 MaskBridge63.ids
  rw [edgesSorted] at x
  have z:=permTotal _ _ (x.symm.trans y) (fun e=>(a e).toNat+(b e).toNat)
  simpa only [pairCount,tot,List.map_map,Function.comp_def] using z

def Good (holes a b : Mask) := ∀ f∈localFaces, ∃s∈f,selected a b holes s=false

private theorem transport (k : Fin 5) (h a b : Mask) (good : Good (h ∘ moveVertex k) a b) :
    Good h (a ∘ moveEdge k) (b ∘ moveEdge k) := by
  intro f hf
  obtain ⟨j,hj,sub⟩:=faceImage k f hf
  obtain ⟨s,hs,no⟩:=good j hj
  obtain ⟨x,hx,rfl⟩:=List.mem_map.mp (sub s hs)
  refine ⟨x,hx,?_⟩
  cases x with
  | lower e=>exact no
  | upper e=>exact no
  | cross x=>
    have sm:=List.all_eq_true.mp (List.all_eq_true.mp smallCross f hf) (.cross x) hx
    have eq:=twice k ⟨x,of_decide_eq_true sm⟩
    simpa only [selected,move,Function.comp_apply,eq] using no

inductive InOrbit : Mask → Prop
  | initial : InOrbit MaskBridge63.hole
  | step {h : Mask} (present : InOrbit h) (k : Fin 5) : InOrbit (h ∘ moveVertex k)

theorem cap {h : Mask} (mem : InOrbit h) (a b : Mask) (free : Good h a b) :
    pairCount MaskBridge63.ids a b≤106 := by
  induction mem generalizing a b with
  | initial=>exact MaskBridge63.max106 a b free
  | step _ k ih=>
    have bound:=ih _ _ (transport k _ a b free)
    rwa [countMove] at bound

#print axioms transport
#print axioms cap
end Orbit63
