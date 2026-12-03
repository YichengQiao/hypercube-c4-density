import Layer67

namespace Witness297
open Shore67
def lines := (include_str "h11-297.edges").trim.splitOn "\n"
def parse (s : String) : Option (Nat×Nat) := do
  match s.trim.splitOn " " with
  | [a,b] => return (← a.toNat?, ← b.toNat?)
  | _ => none
def edges := lines.filterMap parse
def unit (e : Nat×Nat) := (List.finRange 7).any (fun d=> (e.1 ^^^ e.2) == 2^d.val)
def has (x y : Nat) := edges.contains (min x y,max x y)
def incident : Array Nat := ((List.range 128).map (fun x=>
  ((List.range 6).map (fun i=>if has x (x ^^^ 2^i) then 2^i else 0)).sum)).toArray
def layers : Facet67.Layers := fun l x=>⟨(incident[x.val+64*l.toNat]!)%64,by omega⟩
def H (x : V) := !has x.val (x.val+64)
/-- The original endpoint list parses in full, contains 297 different unit edges and gives
    a genuine Q7 on the 128 physical vertices with 53 vertical edges. -/
theorem actual :
  lines.length=297 ∧ edges.length=297 ∧ edges.Nodup ∧
  (∀ e∈edges,e.1<e.2 ∧ e.2<128 ∧ unit e=true) ∧
  Tripod67.Consistent layers ∧ (∀l,SquareFree (layers l)) ∧ Tripod67.VerticalClean layers H ∧
  Measure67.holes H=11 ∧ Layer67.horizontal layers=244 := by
  unfold SquareFree Tripod67.Consistent Tripod67.VerticalClean
  constructor <;> first | native_decide | skip
  all_goals
    refine ⟨by native_decide,by native_decide,?_,by native_decide,by native_decide,by native_decide,
        by native_decide,by native_decide⟩
    intro e he
    exact of_decide_eq_true ((List.all_eq_true.mp (show edges.all (fun e=>decide (e.1<e.2 ∧ e.2<128 ∧
        unit e=true))=true by native_decide)) e he)
#print axioms actual
end Witness297
