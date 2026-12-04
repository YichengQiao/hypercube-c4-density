import Triple89
namespace Least89
open Core75 Fold75 Degree75 Shared78 Project80 PairBase78 Columns79 Budget81 Defect80 Parity81
set_option maxHeartbeats 1500000
theorem square (w c f b n:Nat)(size:w≤2)(roots:2*c+w≤11)
   (ext:b≤2*w)(sum:10≤c+f+b)
   (mode:(f=0)∨(b=0 ∧ n≥11 ∧ n+2*f=11+5*w+w%2)):False:=by omega
def eleven (g:Graph):= ∀i H,Cases85.Case g H i 15 11→colCost g H i≠0 ∧ colCost g H i≠4 ∧ colCost g H i≠3
theorem upper (g H:Graph)(e:edgeCount g=683)(d:scaled g=456)
    (all:∀a,13≤value g a)(o:allOdd H)(t:distance g H=15):
    ∃a,value g a=13 ∧ colCost g H a≤3:=by
  let W:=Ledger80.xorWord g H
  have b:Ledger80.xorWord g W=H:=by
    funext x;unfold W Ledger80.xorWord;cases g x <;>cases H x<;>rfl
  have p:=Ledger80.cost g W
  rw [b,t]at p
  obtain ⟨i,l,v⟩:=Triple89.pivot _ _ e d p.symm ((Ledger80.parity g W).mp (by rw [b];exact o)) all
  exact ⟨i,l,v⟩
theorem first (g H:Graph)(e:edgeCount g=683)(d:scaled g=456)
    (all:∀a,13≤value g a)(o:allOdd H)(t:distance g H=15)
    (j:Axis)(A:PairBase78.isA g j)(odd:col H j%2=1):
    ∃a,value g a=13 ∧ colCost g H a≤2:=by
  let W:=Ledger80.xorWord g H
  have b:Ledger80.xorWord g W=H:=by
    funext x;unfold W Ledger80.xorWord;cases g x <;>cases H x<;>rfl
  have p:=Ledger80.cost g W
  rw [b,t]at p
  have evenCols(i:Axis)(ne:i≠j):col W i%2=0:=by
    change colCost g H i%2=0
    have a:=Columns79.parity g H i
    have v:=Columns79.allParity H o i j
    rw [A.2 i ne]at a
    omega
  obtain ⟨i,l,v⟩:=Triple89.narrow _ _ e d p.symm ((Ledger80.parity g W).mp (by rw [b];exact o)) all j evenCols
  exact ⟨i,l,v⟩
theorem remaining (g:Graph)(f:free g)(e:edgeCount g=683)(d:scaled g=456)
   (p:Depth86.Inputs g)(old:Five87.Finite g)(q:Seven88.Finite g)(s:Nine89.Finite g)(b:eleven g):
   ∃i H,Cases85.Case g H i 15 (value g i) ∧
     ((value g i=11 ∧ 1≤colCost g H i ∧ colCost g H i≤2) ∨
      (value g i=13 ∧ colCost g H i≤3)):=by
  obtain ⟨_,i,H,a,h,u⟩:=Nine89.eleven g f e d p old q s
  rcases h with h|h
  · refine ⟨i,H,a,Or.inl ⟨h,?_⟩⟩
    rw [h]at a
    obtain ⟨x,y,z⟩:=b i H a
    omega
  have all(j:Axis):13≤value g j:=by rw [←h];exact a.leastV j
  obtain ⟨j,n,v⟩:=upper g H e d all a.near.1.1 a.cost
  obtain ⟨K,k⟩:=Cases85.reduce g H j f e d (by intro l;rw [n];exact all l) a.near.1
  have z:=k.near.2 H a.near.1.1 k.cost.symm
  rw [a.cost]at k
  exact ⟨j,K,k,Or.inr ⟨n,Nat.le_trans z v⟩⟩
def both (g:Graph):=∀i H,Cases85.Case g H i 15 11→1≤colCost g H i→colCost g H i≤2→False
theorem thirteen (g:Graph)(f:free g)(e:edgeCount g=683)(d:scaled g=456)
   (p:Depth86.Inputs g)(old:Five87.Finite g)(q:Seven88.Finite g)(s:Nine89.Finite g)
   (b:eleven g)(c:both g): (∀i,13≤value g i) ∧ ∃i H,Cases85.Case g H i 15 13 ∧ colCost g H i≤3:=by
  obtain ⟨i,H,t,u⟩:=remaining g f e d p old q s b
  rcases u with ⟨a,r,v⟩|⟨a,r⟩
  · rw [a]at t
    exact False.elim (c _ _ t r v)
  have all(k:Axis):13≤value g k:=by rw [←a];exact t.leastV k
  rw [a]at t
  exact ⟨all,i,H,t,r⟩
#print axioms thirteen
#print axioms first
#print axioms square
#print axioms upper
#print axioms remaining
end Least89
