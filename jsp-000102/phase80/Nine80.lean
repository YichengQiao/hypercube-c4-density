import Dim80
namespace Nine80
open Core75 Bound75 Repair75 Inside79 Shared78 Columns79 Empty79 Confine80
set_option maxHeartbeats 900000
set_option maxRecDepth 5700
theorem compare (g:Graph)(R:Axis→Graph)(rp:repairs g R)(lo:low g)
    (i j k:Axis)(ij:i≠j)(ik:i≠k)(jk:j≠k)(f:Mark)
    (pf:potential i j (diff (R i) (R j)) f)
    (h:d g R i+d g R j+d g R k+volume f<64):15≤d g R j+colCost g (R i) j+volume f:=by
  let B:=stitch (R i) (R j) j f
  obtain ⟨s,t⟩:=shores _ _ _ _ _ pf (rp i).2 (rp j).2
  have x:=cost g (R i) (R j) i j f
  have e:=BaseTri78.parts i j ij g (R i)
  rw [BaseTri78.kept _ _ _ (rp i).1]at e
  unfold d colCost at *
  rcases uniform B i j ij s t with odd|evenH
  · have z:=lo B odd;unfold B at z;omega
  have op:=Zero79.opposite i j ij B (R k) evenH (fun x hx=>(rp k).2 _ (List.mem_range.mp hx) i j ij ik jk)
  have l:=triangle B (R k) g axes
  simp only [distEq]at l
  unfold B at op l
  omega
theorem few (g:Graph)(R:Axis→Graph)(rp:repairs g R)(lo:low g)(obs:noPendant g R)
    (i j b:Axis)(ij:i≠j)(same:∀k,k≠i→k≠j→k≠b→d g R i+d g R j+d g R k=31):
    ∃f,potential i j (diff (R i) (R j)) f ∧ volume f≤2 ∧
      (∀a,a≠b→stable f a) ∧ 15≤d g R j+colCost g (R i) j+volume f:=by
  obtain ⟨k,ki,kj,kb,_⟩:=Sum79.outside4 i j b b
  have hits:=same k ki kj kb
  have c:=Cut79.bound _ _ ij g (R i) (R j)
  obtain ⟨f,h,size,cap⟩:=Cut79.choose i j ij _ _ (rp i).2 (rp j).2 (by unfold d at hits;omega)
  have fix(a:Axis)(t:a≠i)(u:a≠j)(v:a≠b):=confine g R rp lo obs i j a ij (Ne.symm t) (Ne.symm u)
    (same a t u v) f h size cap
  have z(a:Axis)(ab:a≠b):stable f a:=by
    by_cases e:a=i
    · exact fix k ki kj kb a (.inl e)
    by_cases q:a=j
    · exact fix k ki kj kb a (.inr (.inl q))
    exact fix a e q ab a (.inr (.inr rfl))
  exact ⟨f,h,Dim80.two _ _ z,z,compare g R rp lo _ _ _ ij (Ne.symm ki) (Ne.symm kj) f h (by omega)⟩
theorem nine (g:Graph)(R:Axis→Graph)(rp:repairs g R)(lo:low g)(obs:noPendant g R)
    (i b:Axis)(ib:i≠b)(scores:∀a,a≠i→a≠b→d g R a=11):d g R i≠9:=by
  intro nine
  have each(a:Axis)(ha:a∈common i b):2≤colCost g (R i) a:=by
    obtain ⟨ai,ab⟩:=(memCommon _ _ _).mp ha
    have x:=scores a ai ab
    obtain ⟨f,_,v,_,y⟩:=few g R rp lo obs _ _ b (Ne.symm ai) (by
      intro c ci _ cb;rw [nine,x,scores c ci cb])
    omega
  have t:=totalLe _ _ _ each
  rw [const,Common78.size _ _ ib]at t
  change 6*2≤part (common i b) (diff g (R i)) at t
  have q:=BaseTri78.parts i b ib g (R i)
  unfold d at nine
  omega
#print axioms few
#print axioms nine
end Nine80
