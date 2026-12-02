import ShoreData

namespace ShoreBatch57

open Wedge56 Target56 Shore57

set_option maxRecDepth 200000
set_option maxHeartbeats 12000000

structure Chart where
  side : Bool
  point : Nat
  pack : Nat
  loose : Nat

def physical (e : Nat) := decide (e/8 < 256) && !(e/8).testBit (e%8)
def fixed (s : Bool) (e : Nat) := (e%8 == 7) || ((e/8).testBit 7 == s)
def fixedEdges (s : Bool) := edges.filter (fixed s)
def fourth (s : Bool) (f : Face) := if s then f.2.1 else f.2.2.1

def pattern (x e : Nat) : Bool :=
  if e%8=7 then (e/8 == x || (e/8 != 39 && seed e)) else seed e

def Agrees (s : Bool) (x : Nat) (g : Graph) :=
  ∀e, physical e = true → fixed s e = true → g e = pattern x e

def known (c : Chart) (e : Nat) := physical e && fixed c.side e && pattern c.point e
def blocked (c : Chart) (f : Face) := (f.1%8 == 7) && known c f.1 && known c f.2.2.2 &&
  known c (if c.side then f.2.2.1 else f.2.1)
def cross (c : Chart) := faces.filter (blocked c)
def packs (c : Chart) := faces.filter (fun f => c.pack.testBit (8*f.1 + f.2.1%8))
def loose (c : Chart) := edges.filter c.loose.testBit
def pieces (c : Chart) := fixedEdges c.side ++ (cross c).map (fourth c.side) ++
  (packs c).flatMap boundary ++ loose c

def bins : Nat → List Nat → List Nat
  | 0,l => l
  | _+1,[] => []
  | _+1,[a] => [a]
  | n+1,a::b::t =>
    let q := a::b::t
    bins n (q.filter fun x => x.testBit n) ++ bins n (q.filter fun x => !(x.testBit n))

theorem permBins (n : Nat) (l : List Nat) : (bins n l).Perm l := by
  induction n generalizing l with
  | zero => exact .rfl
  | succ n ih =>
    cases l with
    | nil => exact .rfl
    | cons a l =>
      cases l with
      | nil => exact .rfl
      | cons b l => exact ((ih _).append (ih _)).trans (List.filter_append_perm _ _)

def valid (c : Chart) : Bool :=
  bins 11 (pieces c) == bins 11 edges &&
  decide (total (fixedEdges c.side) (fun e => (pattern c.point e).toNat) +
    3 * (packs c).length + (loose c).length ≤ 682)

private theorem actual : edges.all physical=true := by decide +kernel

private theorem knownTrue (c : Chart) (g : Graph) (ha : Agrees c.side c.point g) (e : Nat)
    (h : known c e = true) : g e=true := by
  simp only [known,Bool.and_eq_true] at h
  exact (ha e h.1.1 h.1.2).trans h.2

private theorem blockedZero (g : Graph) (c : Chart) (ha : Agrees c.side c.point g)
    (hf : ∀f∈faces,full g f=0) (f : Face) (h : f∈cross c) : g (fourth c.side f) = false := by
  have a := List.mem_filter.mp h
  have clean := hf f a.1
  have b := a.2
  simp only [blocked,Bool.and_eq_true] at b
  have v := knownTrue c g ha _ b.1.1.2
  have w := knownTrue c g ha _ b.1.2
  have z := knownTrue c g ha _ b.2
  rcases f with ⟨e,j,k,l⟩
  cases hs : c.side <;> simp only [hs,fourth,Bool.false_eq_true,ite_false,ite_true,full] at * <;>
    simp_all

private theorem short (g : Graph) (q : Face) (h : full g q=0) : occupancy g q≤3 := by
  rcases q with ⟨a,b,c,d⟩
  cases ha:g a <;> cases hb:g b <;> cases hc:g c <;> cases hd:g d <;>
    simp [occupancy,total,boundary,full,ha,hb,hc,hd] at *

theorem upper (c : Chart) (ok : valid c=true) (g : Graph) (ha : Agrees c.side c.point g)
    (hf : ∀f∈faces,full g f=0) : countEdges g≤682 := by
  simp only [valid,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at ok
  let val := fun e => (g e).toNat
  have hp : (pieces c).Perm edges := (permBins 11 _).symm.trans (ok.1 ▸ permBins 11 edges)
  have b := sumPerm val hp
  unfold pieces at b
  rw [sumAppend,sumAppend,sumAppend,sumFlat] at b
  have v := eqTotal (fixedEdges c.side) val (fun e => (pattern c.point e).toNat) (by
    intro e he
    have h := List.mem_filter.mp he
    exact congrArg Bool.toNat (ha e (List.all_eq_true.mp actual e h.1) h.2))
  have z := eqTotal ((cross c).map (fourth c.side)) val (fun _ => 0) (by
    intro e he
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp he
    simp [val,blockedZero g c ha hf q hq])
  have k := leTotal (packs c) (fun q => total (boundary q) val) (fun _ => 3)
    (fun q hq => short g q (hf q (List.mem_filter.mp hq).1))
  have l := sizeBound g (loose c)
  rw [constantTotal,Nat.zero_mul] at z
  rw [constantTotal] at k
  change total (loose c) val ≤ (loose c).length at l
  change total edges val ≤ 682
  omega

end ShoreBatch57
