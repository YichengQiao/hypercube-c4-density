import Three247
import Moment69

namespace Triple69
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

/-- A record gives the ID, eight heavy-hole counts, eight horizontal counts
    and twelve joining counts in the order of the three marked directions. -/
abbrev Row := Array Nat
def parse (s : String) := ((s.splitOn "\n").filter (· != "")).map
  (fun line => (line.splitOn " ").map String.toNat!)
def rows : List Row := (parse (include_str "tri-rows.txt")).map List.toArray
structure Query where
  key : List Nat
  charts : List Nat
def queries : List Query := (parse (include_str "tri-queries.txt")).map
  (fun l=>⟨l.take 14,l.drop 14⟩)
def k (r : Row) (a : Nat) := r[1+a]!
def e (r : Row) (a : Nat) := r[9+a]!
def p (r : Row) (i a : Nat) := r[17+4*i+a]!
def parallel (r : Row) (i j : Nat) :=
  let start:=(List.range 8).filter (fun a=> !a.testBit j)
  ((List.range 4).filter (fun a=> (start[a]!).testBit i)).map (p r j)
def shoreSignature (r : Row) (i : Nat) :=
  let ids:=(List.range 8).filter (fun x=>x.testBit i)
  let others:=(List.range 3).filter (fun j=>j != i)
  let u:=parallel r i others[0]!
  let v:=parallel r i others[1]!
  ids.map (k r) ++ [u.sum,v.sum] ++ ids.map (e r) ++ u ++ v
def needed (r : Row) (q : Query) : Bool :=
  (List.range 3).any fun i=> shoreSignature r i == q.key

/-- Quadrants 2 and 3 make a maximal six-cube, and the negative shore
    of bit 2 has two maximal sheets. The latter must together supply 23
    crossings from cell 1 to 3. -/
def corner (r : Row) : Bool :=
  k r 2 == 5 && k r 3 == 2 && e r 2 == 44 && e r 3 == 40 &&
  p r 0 1 == 23 && p r 1 1 == 23 &&
  ((List.range 4).map (e r)).sum + p r 0 0+p r 0 1+p r 1 0+p r 1 1 == 264

theorem manifest :
    rows.length=109 ∧ queries.length=32 ∧
    ((rows.filter (fun r=> !(queries.any (needed r)))).map (fun r=>r[0]!))=[114,256,384] ∧
    (rows.all (fun r=> queries.any (needed r) || corner r))=true := by native_decide

/-- These two implications are the external physical-to-terminal reduction.
    The query bank and its corresponding generated clauses are explicit. -/
structure Compatible (r : Row) : Prop where
  near : ∀ q∈queries, needed r q=true →
      ∃ b∈Holes68.Three247.boards, b.id∈q.charts ∧ ∃ v : Nat→Bool,Holes68.Sat v b.full
  far : corner r=true → Moment69.BadCompletion

theorem noCompatibleRow (r : Row) (mem : r∈rows) : ¬Compatible r := by
  intro witness
  have d:=List.all_eq_true.mp manifest.2.2.2 r mem
  rcases Bool.or_eq_true_iff.mp d with h|h
  · obtain ⟨q,hq,key⟩:=List.any_eq_true.mp h
    obtain ⟨b,hb,_,v,hv⟩:=witness.near q hq key
    exact Holes68.Three247.noAssignment b hb v hv
  · exact Moment69.excludes (witness.far h)

#print axioms manifest
#print axioms noCompatibleRow
end Triple69
