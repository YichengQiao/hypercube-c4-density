import Triple89
namespace Rank91
open Core75 Fold75 Degree75 Shared78 Project80 PairBase78 Budget81 Defect80 Parity81
theorem short (g W:Graph)(gg:edgeCount g=683)(d:scaled g=472)(sz:edgeCount W=15)
    (h:Ledger80.represents g W):∃i,value g i≤15 ∧ value g i+2*col W i≤17:=by
  apply Classical.byContradiction
  intro no
  obtain ⟨n,a,_,e,p⟩:=physical g
  have b:=totalLe axes (fun _=>19) (fun i=>value g i+2*col W i) (by
    intro i _
    have v:=p i
    have r:=Triple89.account g W h i
    have j:¬(value g i≤15 ∧ value g i+2*col W i≤17):=fun u=>no ⟨i,u⟩
    dsimp only
    omega)
  rw [const,add,scale]at b
  change 8*19≤total axes (value g)+2*edgeCount W at b
  omega
theorem long (g W:Graph)(gg:edgeCount g=683)(d:scaled g=472)(sz:edgeCount W=17):
    ∃i,value g i≤15 ∧ value g i+col W i≤16:=by
  apply Classical.byContradiction
  intro no
  obtain ⟨n,a,_,e,p⟩:=physical g
  have b:=totalLe axes (fun _=>17) (fun i=>value g i+col W i) (by
    intro i _
    have v:=p i
    have j:¬(value g i≤15 ∧ value g i+col W i≤16):=fun u=>no ⟨i,u⟩
    dsimp only
    omega)
  rw [const,add]at b
  change 8*17≤total axes (value g)+edgeCount W at b
  omega
theorem thin (g W:Graph)(gg:edgeCount g=683)(d:scaled g=472)
    (all:∀i,13≤value g i)(sz:edgeCount W=15 ∨ edgeCount W=17)
    (h:Ledger80.represents g W):
    ∃i,(value g i=13 ∧ 2*col W i+11≤edgeCount W) ∨ (value g i=15 ∧ col W i≤1):=by
  obtain ⟨n,a,_,e,p⟩:=physical g
  rcases sz with l|l
  · obtain ⟨i,v,r⟩:=short g W gg d l h
    have u:=all i
    have w:=p i
    exact ⟨i,by omega⟩
  obtain ⟨i,v,r⟩:=long g W gg d l
  have u:=all i
  have w:=p i
  exact ⟨i,by omega⟩
#print axioms short
#print axioms long
#print axioms thin
end Rank91
