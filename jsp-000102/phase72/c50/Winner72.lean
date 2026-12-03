import Bridge68
namespace Winner72
open Holes68 Holes68.Physical LocalCaps63

def edges := parseRows (include_str "q7.edges")
def on (x y : Nat) := edges.contains [Int.ofNat x, Int.ofNat y]
def layer (offset : Nat) (e : Nat) := on (offset+(ends e).1) (offset+(ends e).2)
def holeWord := ((List.range 64).map (fun x=>if on x (x+64) then 0 else 2^x)).sum
def selectedVertical := ((List.range 64).filter (fun x=> !(holeWord.testBit x))).length
def spectrum := (List.range 6).map (fun d=>pairCount (col d) (layer 0) (layer 64))
def missing (s : Position) := !(selected (layer 0) (layer 64) holeWord.testBit s)

theorem squares : squareFree holeWord (layer 0) (layer 64) := by
  have check : (gluedFaces ids faces ends).all (fun f=>f.any missing) = true := by native_decide
  intro f hf
  obtain ⟨s,hs,ok⟩ := List.any_eq_true.mp (List.all_eq_true.mp check f hf)
  exact ⟨s,hs,by simpa [missing] using ok⟩

theorem winner : squareFree holeWord (layer 0) (layer 64) ∧
    selectedVertical=50 ∧ spectrum=[42,40,44,42,42,42] ∧
    spectrum.sum+selectedVertical=302 ∧ edges.length=302 := by
  refine ⟨squares, ?_⟩
  native_decide

#print axioms winner
end Winner72
