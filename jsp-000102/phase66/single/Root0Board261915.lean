import Std.Tactic.BVDecide.LRAT
import Lean
namespace Affine66.Root0Board261915
open Std.Sat
open Std.Tactic.BVDecide

def parseRows (s : String) : List (List Int) :=
  ((s.splitOn "\n").filter (fun l => !l.isEmpty)).map
    (fun l => (l.splitOn " ").map String.toInt!)

def encodeLit (x : Int) : Nat × Bool := (x.natAbs-1,decide (0<x))
def toStd (rows : List (List Int)) : CNF Nat := rows.map (List.map encodeLit)
def Sat (v : Nat→Bool) (rows : List (List Int)) := ∀c∈rows,
  ∃x∈c, v (x.natAbs) = decide (0<x)

theorem noModel (rows : List (List Int)) (valid : ∀c∈rows,∀x∈c,x≠0)
    (h : (toStd rows).Unsat) (v : Nat→Bool) : ¬ Sat v rows := by
  intro model
  have e : (toStd rows).eval (fun n=>v (n+1))=true := by
    apply List.all_eq_true.mpr
    intro c hc
    obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hc
    obtain ⟨x,hx,val⟩ := model l hl
    apply List.any_eq_true.mpr
    refine ⟨encodeLit x,List.mem_map.mpr ⟨x,hx,rfl⟩,?_⟩
    have zp : 0<x.natAbs := Int.natAbs_pos.mpr (valid l hl x hx)
    have eq : x.natAbs-1+1=x.natAbs := by omega
    simpa only [encodeLit,eq,beq_iff_eq] using val
  have bad := h (fun n=>v (n+1))
  simp_all

def core : List (List Int) := parseRows (include_str "core.txt")
def actions : Array LRAT.IntAction :=
  match LRAT.parseLRATProof (include_str "dense.lrat").toUTF8 with
  | .ok data => data
  | .error _ => #[]

theorem validCore : ∀c∈core, ∀x∈c, x≠0 := by
  have v : core.all (fun c => c.all (fun x => x != 0))=true := by native_decide
  intro c hc x hx
  simpa using List.all_eq_true.mp (List.all_eq_true.mp v c hc) x hx

theorem verified : LRAT.check actions (toStd core)=true := by native_decide
theorem core_unsat (v : Nat→Bool) : ¬ Sat v core :=
  noModel core validCore (LRAT.check_sound actions _ verified) v

def full : List (List Int) := parseRows (include_str "full.txt")
def corePositions : List Nat := (((include_str "core.ids").splitOn "\n").filter (fun l => !l.isEmpty)).map String.toNat!
def projection (clauses : List (List Int)) (ks : List Nat) : List (List Int) :=
  let a := clauses.toArray
  ks.filterMap (fun i => a[i-1]?)

theorem projected : projection full corePositions=core := by native_decide

theorem projection_subset (rows : List (List Int)) (ks : List Nat) (c : List Int)
    (hc : c∈projection rows ks) : c∈rows := by
  obtain ⟨k,_,hk⟩ := List.mem_filterMap.mp hc
  simpa using Array.mem_of_getElem? hk

theorem full_unsat (v : Nat→Bool) : ¬ Sat v full := by
  intro sol
  apply core_unsat v
  intro c hc
  rw [← projected] at hc
  exact sol c (projection_subset full corePositions c hc)

#print axioms core_unsat
#print axioms full_unsat
end Affine66.Root0Board261915

