import Std.Tactic.BVDecide.LRAT
import Lean
namespace Holes68
open Std.Sat
open Std.Tactic.BVDecide
def parseRows (s : String) : List (List Int) :=
  ((s.splitOn "\n").filter (fun l => !l.isEmpty)).map (fun l => (l.splitOn " ").map String.toInt!)
def encodeLit (x : Int) : Nat × Bool := (x.natAbs-1,decide (0<x))
def toStd (rows : List (List Int)) : CNF Nat := rows.map (List.map encodeLit)
def Sat (v : Nat→Bool) (rows : List (List Int)) := ∀ c ∈ rows, ∃ x ∈ c, v x.natAbs = decide (0<x)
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

structure Board where
  id : Nat
  holes : Nat
  goals : List Nat
  full : List (List Int)
  core : List (List Int)
  ids : List Nat
  actions : Array LRAT.IntAction
def packet (i h : Nat) (goals : List Nat) (full core ids trace : String) : Board :=
  ⟨i,h,goals,parseRows full,parseRows core,((ids.splitOn "\n").filter (!·.isEmpty)).map String.toNat!,
  match LRAT.parseLRATProof trace.toUTF8 with | .ok a => a | .error _ => #[]⟩
def projection (clauses : List (List Int)) (ks : List Nat) : List (List Int) :=
  let a:=clauses.toArray
  ks.filterMap (fun i=>a[i-1]?)
def checked (p : Board) : Bool :=
  ((p.core.all (fun c=>c.all (fun x=>x != 0))) && (projection p.full p.ids == p.core)) &&
    LRAT.check p.actions (toStd p.core)
theorem fullUnsat (p : Board) (hp : checked p = true) (v : Nat→Bool) : ¬ Sat v p.full := by
  simp only [checked,Bool.and_eq_true,beq_iff_eq] at hp
  have valid : ∀c∈p.core,∀x∈c,x≠0 := by
    intro c hc x hx
    simpa using List.all_eq_true.mp (List.all_eq_true.mp hp.1.1 c hc) x hx
  intro s
  apply noModel p.core valid (LRAT.check_sound p.actions _ hp.2) v
  intro c hc
  rw [← hp.1.2] at hc
  obtain ⟨k,_,hk⟩:=List.mem_filterMap.mp hc
  exact s c (by simpa using Array.mem_of_getElem? hk)
end Holes68
