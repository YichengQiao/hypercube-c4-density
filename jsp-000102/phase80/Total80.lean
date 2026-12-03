import Tied80
import Pattern80
namespace Total80
open Core75 Bound75 Shared78 Inside79 Empty79 Columns79 Project80 Confine80
set_option maxHeartbeats 880000
set_option maxRecDepth 4800
def sole (g:Graph)(R:Axis→Graph)(i:Axis):=d g R i=10 ∧ ∀a,a≠i→d g R a=11
def singles (g:Graph)(R:Axis→Graph)(i:Axis):=
  total (plane i) (fun a=>if colCost g (R i) a=1 then 1 else 0)
-- External input TEN, SINGLE and the three short-pivot cases of two/.
def smallPivots (g:Graph)(R:Axis→Graph):=∀i,sole g R i→∀j,i≠j→
    ∃f,potential i j (diff (R i) (R j)) f ∧ volume f≤3
def starTest (g:Graph)(R:Axis→Graph):=∀i,sole g R i→singles g R i<4
def pairTest (g:Graph)(R:Axis→Graph):=∀i j b,i≠j→i≠b→j≠b→d g R i=10→d g R j=10→
    (∀a,a≠i→a≠j→a≠b→d g R a=11)→
    ∀f,potential i j (diff (R i) (R j)) f→volume f≤2→(∀a,a≠b→stable f a)→False
theorem single (g:Graph)(R:Axis→Graph)(rp:repairs g R)(lo:low g)(small:smallPivots g R)
    (i:Axis)(s:sole g R i):4≤singles g R i:=by
  let z:=fun a:Axis=>if colCost g (R i) a=1 then 1 else 0
  have a(j:Axis)(hj:j∈plane i):2≤colCost g (R i) j+z j:=by
    have ji:=((memCommon _ _ _).mp hj).1
    obtain ⟨f,p,t⟩:=small i s j (Ne.symm ji)
    obtain ⟨k,ki,kj,_⟩:=Sum79.outside4 i j i j
    have x:=s.1;have y:=s.2 j ji;have u:=s.2 k ki
    have c:=Nine80.compare g R rp lo _ _ _ (Ne.symm ji) (Ne.symm ki) (Ne.symm kj) f p (by omega)
    unfold z;split <;>omega
  have b:=totalLe (plane i) _ _ a
  rw [const,seven,add] at b
  change 7*2≤part (plane i) (diff g (R i))+singles g R i at b
  have c:=parts g (R i) i
  have eq:distance g (R i)=10:=s.1
  omega
theorem bound (g:Graph)(R:Axis→Graph)(rp:repairs g R)(lo:low g)
    (ext:excluded g R)(scarce:Tied80.scarce g)(obs:noPendant g R)
    (small:smallPivots g R)(star:starTest g R)(pair:pairTest g R):
    88≤total axes (d g R) ∧ (Totals79.someTie g R→98≤total axes (d g R)):=by
  have h:=Tied80.tied g R rp lo ext scarce
  refine ⟨?_,h⟩
  by_cases cap:total axes (d g R)≤87
  · have u:Pattern80.all31 (d g R):=by
      intro i j k ij ik jk
      have low:=Sum79.thirty g R rp lo _ _ _ ij ik jk
      by_cases t:ties g R i j k
      · have z:=h ⟨i,j,k,ij,ik,jk,t⟩
        omega
      unfold ties at t;omega
    rcases Pattern80.classify (d g R) u cap with ⟨i,b,ib,v,a⟩|⟨i,q⟩|⟨i,j,b,ij,ib,jb,v,w,_,_,a⟩
    · exact ((Nine80.nine _ _ rp lo obs _ _ ib a) v).elim
    · have x:=single _ _ rp lo small i q
      have y:=star i q
      omega
    obtain ⟨f,p,x,y,_⟩:=Nine80.few _ _ rp lo obs i j b ij (fun k ki kj kb=>by rw [v,w,a k ki kj kb])
    exact (pair _ _ _ ij ib jb v w a _ p x y).elim
  omega
#print axioms single
#print axioms bound
end Total80
