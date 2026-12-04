import MixKernel92
namespace MixKernel92
-- A leaf holds 32 consecutive clauses in a little-endian word.
inductive Dense where
  | leaf (width word : Nat)
  | node (left right : Dense)

def digits : Nat → Nat → Clause
  | 0, _ => []
  | n+1, word =>
    let a := word % 131072
    if a = 0 then []
    else (if a%2 = 0 then Int.ofNat (a/2) else -Int.ofNat (a/2)) ::
         digits n (word/131072)

-- The block index is read least significant bit first.
def lookup : Dense → Nat → Nat → Clause
  | .leaf n w, _, i => digits n (w >>> (17*n*i))
  | .node l r, h, i =>
    if h%2 = 0 then lookup l (h/2) i else lookup r (h/2) i

def fetch (f : Dense) (i : Nat) : Clause :=
  lookup f ((i-1)/32) ((i-1)%32)

def present (n : Nat) (f : Dense) : Tree → Bool
  | .row i c => (0 < i) && (i ≤ n) && (fetch f i == c)
  | .join l r => present n f l && present n f r

def Model (n : Nat) (f : Dense) (v : Nat → Bool) :=
  ∀ i, 0 < i → i ≤ n → sat v (fetch f i)

theorem subset (n : Nat) (f : Dense) (v : Nat → Bool) (h : Model n f v)
    (t : Tree) (p : present n f t = true) : Holds v t := by
  induction t with
  | row i c =>
    simp only [present,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at p
    exact satClause v c (p.2 ▸ h i p.1.1 p.1.2)
  | join l r ih jh =>
    have e : present n f l = true ∧ present n f r = true := by simpa [present] using p
    exact ⟨ih e.1,jh e.2⟩

open Lean Elab Command
private def dense (rows : Array (Nat × Nat)) : Nat → Nat → Nat → Expr
  | 0,i,_ =>
    let (w,p) := rows[i]?.getD (0,0)
    mkApp2 (mkConst ``Dense.leaf) (mkNatLit w) (mkNatLit p)
  | h+1,i,k =>
    mkApp2 (mkConst ``Dense.node) (dense rows h i (2*k)) (dense rows h (i+k) (2*k))

elab "dense_mix " key:ident packet:str : command => do
  let rows := ((packet.getString.splitOn "\n").map fun s =>
    let pair := s.splitOn " "
    (pair.head!.toNat!,pair.tail.head!.toNat!)).toArray
  let name := Name.mkSimple "MixKernel92" ++ key.getId ++ `full
  liftCoreM (addDecl (.defnDecl {
    name:=name,levelParams:=[],type:=mkConst ``Dense,value:=dense rows (Nat.log2 (rows.size-1) + 1) 0 1,
    hints:=.abbrev,safety:=.safe}))
#print axioms subset
end MixKernel92
