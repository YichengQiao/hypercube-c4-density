import Nine80
namespace Pattern80
open Core75 Bound75 Shared78 Sum79
set_option maxHeartbeats 800000
def all31(w:Axis→Nat):=∀i j k:Axis,i≠j→i≠k→j≠k→31≤w i+w j+w k
def one10(w:Axis→Nat):=∃i:Axis,w i=10 ∧ ∀a,a≠i→w a=11
def two10(w:Axis→Nat):=∃i j b:Axis,i≠j∧i≠b∧j≠b∧w i=10∧w j=10∧
    11≤w b∧w b≤12∧∀a,a≠i→a≠j→a≠b→w a=11
def one9(w:Axis→Nat):=∃i b:Axis,i≠b∧w i=9∧∀a,a≠i→a≠b→w a=11
theorem classify (w:Axis→Nat)(minima:all31 w)(cap:total axes w≤87):
    one9 w ∨ one10 w ∨ two10 w:=by
  have some:∃i:Axis,w i≤10:=by
    apply Classical.byContradiction;intro no
    have m(a:Axis):11≤w a:=by
      have t:¬w a≤10:=fun v=>no ⟨a,v⟩
      omega
    have q:=totalLe axes _ _ (fun a _=>m a)
    rw [const]at q;change 8*11≤total axes w at q;omega
  obtain ⟨i,hi⟩:=some
  have short(j:Axis)(ij:i≠j)(heavy:∀a,a≠i→a≠j→12≤w a):False:=by
    obtain ⟨k,ki,kj,_⟩:=outside4 i j i j
    have v:=minima _ _ _ ij (Ne.symm ki) (Ne.symm kj)
    have h:=collect _ _ _ ij (Ne.symm ki) (Ne.symm kj) w 12 (fun a ai aj _=>heavy a ai aj)
    omega
  have sec:∃j:Axis,i≠j∧w j≤11∧(∀a,a≠i→a≠j→11≤w a):=by
    by_cases p:∃j:Axis,i≠j∧w j≤10
    · obtain ⟨j,ij,hj⟩:=p
      exact ⟨j,ij,by omega,fun a ai aj=>by have z:=minima i j a ij (Ne.symm ai) (Ne.symm aj);omega⟩
    have t(a:Axis)(ai:a≠i):11≤w a:=by
      have :¬w a≤10:=fun z=>p ⟨a,Ne.symm ai,z⟩
      omega
    by_cases u:∃j:Axis,i≠j∧w j≤11
    · obtain ⟨j,ij,hj⟩:=u
      exact ⟨j,ij,hj,fun a ai _=>t a ai⟩
    obtain ⟨j,ji,_⟩:=outside4 i i i i
    exact (short j (Ne.symm ji) (fun a ai _=>by
      have :¬w a≤11:=fun z=>u ⟨a,Ne.symm ai,z⟩
      omega)).elim
  obtain ⟨j,ij,hj,lower⟩:=sec
  have both:20≤w i+w j:=by
    by_cases s:20≤w i+w j
    · exact s
    exact (short j ij (fun a ai aj=>by have t:=minima _ _ _ ij (Ne.symm ai) (Ne.symm aj);omega)).elim
  have bd(a:Axis)(ai:a≠i)(aj:a≠j):w i+w j+w a≤32:=by
    have e:=collect _ _ _ ij (Ne.symm ai) (Ne.symm aj) w 11 (fun b u v _=>lower b u v)
    omega
  have special:∃b:Axis,b≠i∧b≠j∧∀a,a≠i→a≠j→a≠b→w a=11:=by
    by_cases p:∃b:Axis,b≠i∧b≠j∧12≤w b
    · obtain ⟨b,bi,bj,hb⟩:=p
      let L:=Pivot79.outside i j b
      have q:(i::j::b::L).Perm axes:=(Large79.splitAxes _ _ _ ij (Ne.symm bi) (Ne.symm bj)).2.2.2
      have e:=Large79.reordering q w
      change w i+(w j+(w b+total L w))=total axes w at e
      have len:=q.length_eq
      change L.length+1+1+1=8 at len
      have low(a:Axis)(ah:a∈L):11≤w a:=by
        have f:a≠i∧a≠j∧a≠b:=by simpa [L,Pivot79.outside,Sites75.member]using ah
        exact lower _ f.1 f.2.1
      refine ⟨b,bi,bj,fun a ai aj ab=>?_⟩
      have mem:a∈L:=by simp [L,Pivot79.outside,Sites75.member,ai,aj,ab]
      exact (Fine79.saturated L _ _ low (by rw [const];omega) a mem).symm
    obtain ⟨b,bi,bj,_⟩:=outside4 i j i j
    exact ⟨b,bi,bj,fun a ai aj _=>by
      have m:=lower a ai aj
      have z:¬12≤w a:=fun u=>p ⟨a,ai,aj,u⟩
      omega⟩
  obtain ⟨b,bi,bj,hb⟩:=special
  by_cases nine:w i=9
  · left;refine ⟨i,b,Ne.symm bi,nine,fun a ai ab=>?_⟩
    by_cases z:a=j
    · rw [z];omega
    exact hb a ai z ab
  right
  have z:=bd b bi bj
  have l:=lower b bi bj
  by_cases ten:w j=10
  · exact .inr ⟨i,j,b,ij,Ne.symm bi,Ne.symm bj,by omega,ten,l,by omega,hb⟩
  left
  refine ⟨i,by omega,fun a ai=>?_⟩
  by_cases eq:a=j
  · rw [eq];omega
  have t:=lower a ai eq
  have h:=bd a ai eq
  omega
#print axioms classify
end Pattern80
