import Layer76
import Terminal176
namespace Problem76.Instance
open Core75 Fold75 Degree75 Repair75 Edge76 Charges76
set_option maxHeartbeats 2500000
theorem noSpend (p:Instance)(h:p.tight)(all:Q p.F=0)(v:Nat)(hv:v∈V)
    (l:atV p.E v+atV p.E (step v p.k)≤10)(j:Axis):p.R v j=false:=by
  cases q:p.R v j
  · rfl
  · have t:=p.ground h _ hv _ q
    have z:=p.losses h v hv t
    have m:1≤atV p.R v:=by
      have w:=Sites75.one axes Sites75.nodup j (Sites75.member j) (fun i=>(p.R v i).toNat)
      change (p.R v j).toNat≤atV p.R v at w
      rw [q]at w
      exact w
    have a:=(cleanAll _ all _ hv).1
    have b:=(cleanAll _ all _ (small v p.k hv)).1
    omega

theorem oneImpossible (p:Instance)(c:p.cut x i)(d:p.cut z m)(n:disjoint x i z m)
    (cx:p.E x p.k=true)(a:p.a=1):False:=by
  let y:=step x i
  have hy:y∈V:=small _ _ c.1
  obtain ⟨k,t,_,_⟩:=p.separated c d n
  have cy:p.E y p.k=false:=p.gap t.1 cx
  have all:Q p.F=0:=by
    have f:=p.limit;have u:=k.2
    omega
  have dx:atV p.E x=4 ∧ atV p.E y=4:=by
    have u:=((num p.E x).2.2.1 t.2.2.1).1
    have v:=((num p.E y).2.2.1 t.2.2.2).1
    have s:=p.sumDeg c
    change _+atV p.E y+_= _ at s
    rw [t.2.1,t.1.1,t.1.2,a] at s
    omega
  have nx:=p.far c d n (by omega) _ c.1 rfl
  have ny:=p.far c d n (by omega) _ hy (along _ _ _ c.2.1)
  have budget:atV p.E x+atV p.E (step x p.k)≤10:=by have v:=nx.2;omega
  have fee(j:Axis):p.R x j=false:=p.noSpend k all x c.1 budget j
  have away(j:Axis):p.R (step x p.k) j=false:=
    p.noSpend k all _ (small _ _ c.1) (by rw [twice];omega) j
  have endFee(j:Axis):p.R y j=false:=by
    cases q:p.R y j
    · rfl
    · have f:=p.ground k _ hy _ q
      rw [cy] at f;cases f
  obtain ⟨j,b⟩:=p.someArm (show 0<p.arms x i by rw [t.1.2,a];decide)
  have buy:=p.buys c b
  have dst:=p.aimed x i j
  have w:p.payer x i j=slot (step x j) i:=by
    rcases dst with e|e|e
    · rw [e]at buy
      have f:p.R x j=true:=(get _ _ _).symm.trans buy.2
      rw [fee]at f;cases f
    · rw [e]at buy
      have f:p.R y j=true:=(get _ _ _).symm.trans buy.2
      rw [endFee]at f;cases f
    · exact e
  rw [w]at buy
  have full:=p.full k _ (small _ _ c.1) _ buy
  have disagree (l:Axis)(ne:l≠p.k)(h:p.E (step x l) p.k=true):
      p.E x l≠p.E (step x p.k) l:=by
    have u:=p.exactVertical k l ne x c.1
    rw [fee,away]at u
    simp only [shape,h,cx]at u
    have g:∀a b:Bool,twin (true,true,a,b)=0∧solid (true,true,a,b)=0→a≠b:=by decide +kernel
    exact g _ _ u
  have data:Terminal176.Data p.E p.k i j x:=
    ⟨cx,cy,c.2.2.2,full,b.2.2.1,b.2.2.2,p.other t a b,disagree,
     fun l _ _ _=>(p.exactVertical k i c.2.1 _ (small _ _ c.1)).1,
     dx.1,dx.2,nx.2,ny.1,(cleanAll _ all _ c.1).1,(cleanAll _ all _ hy).1,
     (cleanAll _ all _ (small _ _ c.1)).1,(cleanAll _ all _ (small _ _ hy)).1⟩
  exact Terminal176.impossible _ _ _ _ _ c.1 c.2.1 b.2.1 (Ne.symm b.1) p.odd data
#print axioms oneImpossible
end Problem76.Instance
