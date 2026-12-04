import Pivot90
import Stable89
namespace Bound90
open Core75 Fold75 Degree75 Shared78 Project80 PairBase78 Columns79 Budget81 Defect80 Parity81
set_option maxHeartbeats 1500000
structure Before (g:Graph):Prop where
  p:Depth86.Inputs g
  old:Five87.Finite g
  q:Seven88.Finite g
  s:Nine89.Finite g
  b:Least89.eleven g
  c:Least89.both g
def excluded (g:Graph)(z:Nat):=∀i H,Cases85.Case g H i 15 13→
    Pivot90.best g H i→colCost g H i=z→False
def multi (g:Graph)(z n:Nat):=∀i H,Cases85.Case g H i 15 13→
    Pivot90.best g H i→colCost g H i=z→Five87.low g H i=n→False
structure Tests (g:Graph):Prop where
  flat:excluded g 0
  one:excluded g 1
  rows:∀z n,2≤z→z≤3→2≤n→n≤6→multi g z n
theorem no57 (g:Graph)(f:free g)(e:edgeCount g=683)(d:scaled g=456)
    (p:Before g)(a:Tests g):False:=by
  obtain ⟨_,i,H,c,s⟩:=Least89.thirteen g f e d p.p p.old p.q p.s p.b p.c
  obtain ⟨j,K,k,z,w⟩:=Pivot90.choose _ _ _ c s
  have r:colCost g K j≠0:=a.flat j K k w
  have u:colCost g K j≠1:=a.one j K k w
  have n:=Pivot90.shores _ _ _ k (by omega)
  exact a.rows (colCost g K j) (Five87.low g K j) (by omega) z n.1 n.2 j K k w rfl rfl
theorem bound (g:Graph)(f:free g)(e:edgeCount g=683)(old:Stable89.floor)
    (run:scaled g=456→Before g ∧ Tests g):472≤scaled g:=by
  have l:=old g f e
  have n:scaled g≠456:=fun d=>no57 g f e d (run d).1 (run d).2
  obtain ⟨k,u,a,_⟩:=Parity81.physical g
  omega
#print axioms no57
#print axioms bound
end Bound90
