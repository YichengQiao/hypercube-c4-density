import ShoreData

namespace Shore57
open Wedge56 Target56
set_option maxRecDepth 200000
set_option maxHeartbeats 12000000

def physical (e : Nat) := decide (e/8 < 256) && !(e/8).testBit (e%8)
def fixed (s : Bool) (e : Nat) := (e%8 == 7) || ((e/8).testBit 7 == s)
def Agrees (s : Bool) (g : Graph) := ∀ e, physical e = true → fixed s e = true → g e = seed e
def fixedEdges (s : Bool) := edges.filter (fixed s)
def good (s : Bool) (e : Nat) := physical e && fixed s e && seed e
def blocked (s : Bool) (f : Face) := (f.1%8 == 7) && good s f.1 && good s f.2.2.2 &&
    good s (if s then f.2.2.1 else f.2.1)
def fourth (s : Bool) (f : Face) := if s then f.2.1 else f.2.2.1
def cross (s : Bool) := faces.filter (blocked s)
def packs (s : Bool) := faces.filter (fun f => (packMask s).testBit (8*f.1 + f.2.1%8))
def loose (s : Bool) := edges.filter (looseMask s).testBit
def pieces (s : Bool) := fixedEdges s ++ (cross s).map (fourth s) ++ (packs s).flatMap boundary ++ loose s

private def bins : Nat → List Nat → List Nat
  | 0,l => l
  | _+1,[] => []
  | _+1,[a] => [a]
  | n+1,a::b::t =>
    let q := a::b::t
    bins n (q.filter fun x => x.testBit n) ++ bins n (q.filter fun x => !(x.testBit n))
private theorem permBins (n : Nat) (l : List Nat) : (bins n l).Perm l := by
  induction n generalizing l with
  | zero => exact .rfl
  | succ n ih =>
    cases l with
    | nil => exact .rfl
    | cons a l =>
      cases l with
      | nil => exact .rfl
      | cons b l => exact ((ih _).append (ih _)).trans (List.filter_append_perm _ _)

private theorem partitionCheck (s : Bool) : bins 11 (pieces s) = bins 11 edges := by
  cases s <;> decide +kernel
private theorem legal : edges.all physical=true := by decide +kernel
theorem counts (s : Bool) : total (fixedEdges s) (fun e => (seed e).toNat) = 384 ∧
    (cross s).length = 91 ∧ (packs s).length = 59 ∧ (loose s).length = 121 := by
  cases s <;> decide +kernel

private theorem goodTrue (g : Graph) (s : Bool) (ha : Agrees s g) (e : Nat)
    (h : good s e = true) : g e=true := by
  simp only [good,Bool.and_eq_true] at h
  exact (ha e h.1.1 h.1.2).trans h.2

private theorem crossZero (g : Graph) (s : Bool) (ha : Agrees s g)
    (hf : ∀f∈faces,full g f=0) (f : Face) (h : f∈cross s) : g (fourth s f) = false := by
  have a := List.mem_filter.mp h
  have clean := hf f a.1
  have b := a.2
  simp only [blocked,Bool.and_eq_true] at b
  have v := goodTrue g s ha _ b.1.1.2
  have w := goodTrue g s ha _ b.1.2
  have z := goodTrue g s ha _ b.2
  rcases f with ⟨e,j,k,l⟩
  cases s <;> simp only [fourth,Bool.false_eq_true,ite_false,ite_true,full] at * <;>
    simp_all

private theorem short (g : Graph) (q : Face) (h : full g q=0) : occupancy g q≤3 := by
  rcases q with ⟨a,b,c,d⟩
  cases ha:g a <;> cases hb:g b <;> cases hc:g c <;> cases hd:g d <;>
    simp [occupancy,total,boundary,full,ha,hb,hc,hd] at *

theorem upperBound (s : Bool) (g : Graph) (ha : Agrees s g) (hf : ∀f∈faces,full g f=0) :
    countEdges g ≤ 682 := by
  let val := fun e => (g e).toNat
  have hp : (pieces s).Perm edges :=
    (permBins 11 _).symm.trans (partitionCheck s ▸ permBins 11 edges)
  have b := sumPerm val hp
  unfold pieces at b
  rw [sumAppend,sumAppend,sumAppend,sumFlat] at b
  have v := eqTotal (fixedEdges s) val (fun e => (seed e).toNat) (by
    intro e he
    have h := List.mem_filter.mp he
    exact congrArg Bool.toNat (ha e (List.all_eq_true.mp legal e h.1) h.2))
  have z := eqTotal ((cross s).map (fourth s)) val (fun _ => 0) (by
    intro e he
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp he
    simp [val,crossZero g s ha hf q hq])
  have k := leTotal (packs s) (fun q => total (boundary q) val) (fun _ => 3)
    (fun q hq => short g q (hf q (List.mem_filter.mp hq).1))
  have l := sizeBound g (loose s)
  obtain ⟨v0,_,k0,l0⟩ := counts s
  rw [v0] at v
  rw [constantTotal,Nat.zero_mul] at z
  rw [constantTotal,k0] at k
  change total (loose s) val ≤ (loose s).length at l
  change total edges val ≤ 682
  omega

def witness (s : Bool) (e : Nat) := seed e && !(e == removed s)
theorem witnessClean (s : Bool) : countEdges (witness s) = 682 ∧
    faces.all (fun f => full (witness s) f == 0) = true ∧ fixed s (removed s)=false := by
  cases s <;> decide +kernel

theorem exact (s : Bool) :
    (∀g : Graph, Agrees s g → (∀f∈faces,full g f=0) → countEdges g≤682) ∧
    (∃g : Graph, Agrees s g ∧ (∀f∈faces,full g f=0) ∧ countEdges g=682) := by
  refine ⟨upperBound s, witness s, ?_, ?_, (witnessClean s).1⟩
  · intro e _ he
    have ne : e ≠ removed s := by
      intro h
      rw [h,(witnessClean s).2.2] at he
      contradiction
    simp [witness,ne]
  · intro f hf
    exact beq_iff_eq.mp (List.all_eq_true.mp (witnessClean s).2.1 f hf)

#print axioms Shore57.exact
end Shore57


