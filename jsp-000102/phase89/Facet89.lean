import Split88
import Roots89
namespace Facet89
open Core75 Facet86 Groups86 Roots89
set_option maxRecDepth 24000
set_option maxHeartbeats 14000000
def words (b:Bool):=if b then far9 else far8
def target (b:Bool)(i:Fin 7):=
  ((if b then [38,41,41,42,42,42,51] else [38,41,41,41,42,43,51]):List Nat)[i.val]!
def profile (b:Bool)(g:Graph):=size g=target b ∧ joins g=85
def fingerprint (v:Nat):= (List.range 7).map (fun i=>total (List.range 64) fun x=>(v.testBit (64*i+x)).toNat)
theorem nine:far9.length=91 ∧ far9.all (fun m=>fingerprint m==[47,44,44,43,43,43,37])=true:=by decide +kernel
theorem eight:far8.length=161 ∧ far8.all (fun m=>fingerprint m==[47,44,44,44,43,42,37])=true:=by decide +kernel
def aligned (b:Bool)(G:Graph):=∃H,Nonempty (Move G H) ∧ profile b H ∧ ∃m∈words b,codes H m
def tests (b:Bool):=∀m∈words b,∀H,profile b H→codes H m→¬free H
theorem forbidden (b:Bool)(G:Graph)(f:free G)
    (c:profile b G→aligned b G)(a:tests b):¬profile b G:=by
  intro h
  obtain ⟨H,⟨w⟩,p,m,u,t⟩:=c h
  exact a m u H p t (moveFree G H w f)
def leftTwo (g:Graph):=size g=Atlas88.counts 40 42 42 44 ∨ size g=Atlas88.counts 42 42 42 42
theorem alternatives (G:Graph)(f:free G)(old:leftTwo G ∨ profile true G ∨ profile false G)
    (c:∀b,profile b G→aligned b G)(a:tests true):leftTwo G ∨ profile false G:=by
  rcases old with t|t|t
  · exact Or.inl t
  · exact False.elim (forbidden _ _ f (c true) a t)
  exact Or.inr t
theorem even (G:Graph)(f:free G)(old:leftTwo G ∨ profile true G ∨ profile false G)
    (c:∀b,profile b G→aligned b G)(a:∀b,tests b):leftTwo G:=by
  rcases alternatives G f old c (a true) with e|e
  · exact e
  exact False.elim (forbidden _ _ f (c false) (a false) e)
#print axioms eight
#print axioms nine
#print axioms forbidden
#print axioms alternatives
#print axioms even
end Facet89
