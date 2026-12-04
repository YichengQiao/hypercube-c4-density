import Lean

namespace MixKernel92

-- Signed DIMACS clauses keep the original variable numbers.
abbrev Clause := List Int
def sat (v : Nat → Bool) (c : Clause) : Prop :=
  ∃ x ∈ c, v x.natAbs = decide (0 < x)

def clause (v : Nat → Bool) : Clause → Prop
  | [] => False
  | x :: xs => v x.natAbs = !(decide (0 < x)) → clause v xs

theorem satClause (v : Nat → Bool) (xs : Clause) (m : sat v xs) : clause v xs := by
  induction xs with
  | nil => simp [sat] at m
  | cons a xs ih =>
    intro e
    rcases m with ⟨x,member,h⟩
    rcases List.mem_cons.mp member with rfl | inside
    · simp [h] at e
    · exact ih ⟨x,inside,h⟩

inductive Tree where
  | row (id : Nat) (c : Clause)
  | join (l r : Tree)

def Holds (v : Nat → Bool) : Tree → Prop
  | .row _ c => clause v c
  | .join l r => Holds v l ∧ Holds v r

/-- One-based lookup into the full ordered formula, with exact literal order. -/
def Projects (f : List Clause) : Tree → Prop
  | .row i c => i > 0 ∧ f[i-1]? = some c
  | .join l r => Projects f l ∧ Projects f r

theorem selectCore (f : List Clause) (v : Nat → Bool) (m : ∀ c ∈ f, sat v c)
    (t : Tree) (p : Projects f t) : Holds v t := by
  induction t with
  | row i c =>
    have e := p.2
    exact satClause v c (m c (List.mem_of_getElem? e))
  | join a b ih jh => exact ⟨ih p.1,jh p.2⟩

theorem transfer (f : List Clause) (t : Tree) (p : Projects f t)
    (h : ∀ v, Holds v t → False) (v : Nat → Bool) : ¬(∀ c ∈ f, sat v c) :=
  fun m => h v (selectCore f v m t p)

theorem yes (b : Bool) (h : b = false → False) : b = true := by
  cases b
  · exact False.elim (h rfl)
  · rfl
theorem no (b : Bool) (h : b = true → False) : b = false := by
  cases b
  · rfl
  · exact False.elim (h rfl)

open Lean Elab Command
set_option maxRecDepth 200000
set_option maxHeartbeats 0

-- The following elaborator emits ordinary proof terms for kernel checking.
-- Locals use levels, converted to de Bruijn indices at the point of use.
private def refAt (depth position : Nat) := mkBVar (depth-1-position)
private def atom (depth : Nat) (x : Int) : Expr :=
  mkApp (refAt depth 0) (mkNatLit x.natAbs)
private def lit (depth : Nat) (x : Int) : Expr :=
  mkApp3 (mkConst ``Eq [levelOne]) (mkConst ``Bool) (atom depth x) (toExpr (decide (x<0)))
private def typ (depth : Nat) : List Int → Expr
  | [] => mkConst ``False
  | x::xs => .forallE .anonymous (lit depth x) (typ (depth+1) xs) .default

private def ident (i : Nat) := Name.mkSimple ("c" ++ toString i)
private abbrev DB := Std.HashMap Nat (Nat × List Int)
private structure Line where
  id : Nat
  xs : List Int
  hs : List Nat
  deriving Inhabited
private def parse (s : String) : Line :=
  let xs := (s.splitOn " ").map String.toInt!
  ⟨xs.head!.toNat,xs.tail.takeWhile (· != 0),
   ((xs.tail.dropWhile (· != 0)).tail).map Int.toNat⟩

private def prove (db : DB) (base : Nat) (line : Line) : Except String Expr := do
  let mut known : Std.HashMap Int Nat := {}
  let mut depth := base
  for l in line.xs do
    known := known.insert l depth
    depth := depth+1
  let mut lets : List (Expr × Expr) := []
  for key in line.hs do
    let some (idx,xs) := db[key]? | throw "unknown clause"
    let mis := (xs.filter fun l => !known.contains l).eraseDups
    let n := depth + mis.length
    let mut value := refAt n idx
    for l in xs do
      value := mkApp value (refAt n (known.getD l depth))
    match mis with
    | [] =>
      for (t,p) in lets do
        value := .letE `u t p value false
      for l in line.xs.reverse do
        value := .lam `w (lit (known[l]!) l) value .default
      return value
    | [l] =>
      let contrad := Expr.lam `h (lit depth l) value .default
      let implied := mkApp2 (mkConst (if l>0 then ``yes else ``no)) (atom depth l) contrad
      lets := (lit depth (-l),implied)::lets
      known := known.insert (-l) depth
      depth := depth + 1
    | _ => throw "nonunit hint"
  throw "no conflict"

private partial def tree (xs : List Line) (proj : Expr) : Expr × List Expr :=
  match xs with
  | [l] => (mkApp2 (mkConst ``Tree.row) (mkNatLit l.id) (toExpr l.xs),[proj])
  | _ =>
    let n := xs.length/2
    let (a,p) := tree (xs.take n) (.proj ``And 0 proj)
    let (b,q) := tree (xs.drop n) (.proj ``And 1 proj)
    (mkApp2 (mkConst ``Tree.join) a b,p++q)

private def create (name : Name) (lines : List Line) : CoreM Unit := do
  let initial := lines.takeWhile (fun l => l.hs.isEmpty)
  let more := lines.drop initial.length
  if initial.isEmpty || more.isEmpty then throwError "incomplete proof"
  let (t,projections) := tree initial (mkBVar 0)
  let key := name ++ `core
  addDecl (.defnDecl {name:=key,levelParams:=[],type:=mkConst ``Tree,value:=t,
                      hints:=.abbrev,safety:=.safe})
  let mut depth := 1
  let mut db : DB := {}
  let mut binds : List (Name × Expr) := []
  for r in initial do
    binds := (ident r.id,typ depth r.xs)::binds
    db := db.insert r.id (depth,r.xs)
    depth := depth+1
  let mut steps : List (Name × Expr × Expr) := []
  for a in more do
    match prove db depth a with
    | .error e => throwError "{a.id}: {e}"
    | .ok term =>
      steps := (ident a.id,typ depth a.xs,term)::steps
      db := db.insert a.id (depth,a.xs)
      depth := depth+1
  let mut pf := mkBVar 0
  let mut ty := mkConst ``False
  for (i,b,h) in steps do pf := .letE i b h pf false
  for (i,b) in binds do
    pf := .lam i b pf .default
    ty := .forallE i b ty .default
  let val := Expr.forallE .anonymous (mkConst ``Nat) (mkConst ``Bool) .default
  let f := name ++ `derived
  addDecl (.thmDecl {name:=f,levelParams:=[],value:=.lam `v val pf .default,
                     type:=.forallE `v val ty .default})
  let p := mkApp2 (mkConst ``Holds) (mkBVar 0) (mkConst key)
  let result := mkAppN (mkApp (mkConst f) (mkBVar 1)) projections.toArray
  addDecl (.thmDecl {
    name:=name ++ `impossible,levelParams:=[],
    type:=.forallE `v val (.forallE `m p (mkConst ``False) .default) .default,
    value:=.lam `v val (.lam `m p result .default) .default})

elab "prove_mix " key:ident packet:str : command => do
  let lines := ((packet.getString.splitOn "\n").filter (!·.isEmpty)).map parse
  liftCoreM (create (Name.mkSimple "MixKernel92" ++ key.getId) lines)

#print axioms transfer
end MixKernel92
