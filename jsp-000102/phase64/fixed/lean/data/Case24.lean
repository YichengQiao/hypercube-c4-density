import PhysicalHull64
import Lean
namespace Fixed64Hull.Mask24

private def parse (s : String) : List (List Int) :=
  ((s.splitOn "\n").filter (!·.isEmpty)).map fun l => (l.splitOn " ").map String.toInt!
private def terms : List Int → List (Nat×Int)
  | k::c::xs => (k.toNat,c)::terms xs
  | _ => []
private def row : List Int → Farkas62.Row
  | b::w::xs => ⟨terms xs,b,w.toNat⟩
  | _ => ⟨[],0,0⟩
private def group : List Int → Farkas62.Group
  | i::lo::hi::xs => ⟨i.toNat,lo,hi,xs⟩
  | _ => ⟨0,0,0,[]⟩
private def word : List Int → Hull64.Word
  | [a,b] => (a.toNat,b.toNat)
  | _ => (0,0)
private def slots : List Int → List Hull64.Slot
  | i::j::c::xs => ⟨i.toNat,j.toNat,c⟩::slots xs
  | _ => []
private def cell (prices table : String) : Hull64.Cell :=
  let ls := (parse prices).head!
  ⟨(parse table).map word,slots ls.tail!,ls.head!⟩
def base := (parse (include_str "24.base")).map row
def groups := (parse (include_str "24.groups")).map group
def cells := [cell (include_str "24.c0") (include_str "24.t0"),
              cell (include_str "24.c1") (include_str "24.t1")]
set_option maxRecDepth 100000
set_option maxHeartbeats 5000000
theorem supports : cells.all Hull64.checkCell = true := by native_decide
theorem price : Farkas62.check (base ++ cells.map Hull64.asRow) groups = true := by native_decide
theorem impossible (x : Nat → Int) : ¬ Hull64.feasible base groups cells x :=
  Hull64.exclude base groups cells supports price x
private def quad : List Int → PhysicalHull64.Quad
  | [a,b,c,d] => ⟨a.toNat,b.toNat,c.toNat,d.toNat⟩
  | _ => default
def orbits := (parse (include_str "24.orbits")).map quad
def frame0 := (parse (include_str "24.f0")).map quad
def frame1 := (parse (include_str "24.f1")).map quad
private theorem positions₀ : PhysicalHull64.positions orbits frame0 cells[0]! = true := by native_decide
private theorem positions₁ : PhysicalHull64.positions orbits frame1 cells[1]! = true := by native_decide
theorem physicalImpossible (g : Nat → Bool)
    (caps : Farkas62.Feasible base groups (PhysicalHull64.orbitSum g orbits))
    (p₀ : PhysicalHull64.Projects g frame0 cells[0]!)
    (p₁ : PhysicalHull64.Projects g frame1 cells[1]!) : False := by
  apply impossible (PhysicalHull64.orbitSum g orbits)
  refine ⟨caps,?_⟩
  have h₀ := PhysicalHull64.project g orbits frame0 cells[0]! positions₀ p₀
  have h₁ := PhysicalHull64.project g orbits frame1 cells[1]! positions₁ p₁
  intro c hc
  change c ∈ [_,_] at hc
  rcases List.mem_cons.mp hc with h | h
  · subst c;exact h₀
  · rcases List.mem_cons.mp h with h | h
    · subst c;exact h₁
    · cases h
#print axioms impossible
#print axioms physicalImpossible
end Fixed64Hull.Mask24

