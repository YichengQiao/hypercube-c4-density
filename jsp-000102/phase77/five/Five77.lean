import Flat77

namespace Payers77.Instance
open Core75 Fold75 Degree75 Budget76 Edge76 Repair75 Sectors76
set_option maxHeartbeats 1000000
set_option maxRecDepth 6400

theorem dropArm (p:Instance)(t:p.E x p.k=true)(u:p.E (step x i) p.k=false)
    (hit:p.overlap x i b)(ttP:TT p.r p.k (p.payer x i b)=true):p.F x b=false:=by
  have a:p.E (step x b) p.k=true:=by
    rcases p.aimed x i b with e|e|e <;>rw [e,tt] at ttP
    · exact (Bool.and_eq_true_iff.mp ttP).2
    · have z:p.E (step x i) p.k=true:=(Bool.and_eq_true_iff.mp ttP).1
      rw [u] at z;cases z
    · exact (Bool.and_eq_true_iff.mp ttP).1
  simp [F,fold,hit.2.1,hit.2.2.1,t,a]

theorem drop (p:Instance)(w:p.W=0)(c:p.cut x i)(t:p.E x p.k=true)(u:p.E (step x i) p.k=false):
    atV p.F x + p.arms x i ≤ 7:=by
  have v:p.F x i=false:=by simp [F,fold,t,u,c.2.1,c.2.2.2]
  have pt(b:Axis):(p.F x b).toNat+p.hit x i b+(if b=i then 1 else 0)≤1:=by
    by_cases j:b=i
    · subst b;simp [v,hit,overlap]
    by_cases h:p.overlap x i b
    · have r:=p.dropArm t u h (p.zeroBuy w (p.buys c h))
      simp [j,hit,h,r]
    · simpa [j,hit,h] using Bool.toNat_le (p.F x b)
  have e:=totalLe axes _ _ (fun b _=>pt b)
  simp only [add,const,axLen,pick axes Sites75.nodup,if_pos (Sites75.member _)] at e
  change atV p.F x+p.arms x i+1≤8*1 at e
  omega

theorem fiveLimit (p:Instance)(a:p.a=5):Q p.E=0 ∧ p.W=0 ∧ Q p.F=4:=by
  have v:=p.limit
  have n:4≤Q p.E+Q p.F:=(entire p.r p.k p.odd).2
  omega

theorem flatLimit (p:Instance)(q:Q p.E=0)(t:Q p.F≤4)(s:Bool):shoreQ p.F p.k s=2:=by
  have u(b:Bool):2≤shoreQ p.E p.k b+shoreQ p.F p.k b:=(bounds p.r p.k p.odd b false).2.2.2.2
  have h(L:Lab):shoreQ L p.k s+shoreQ L p.k (!s)=Q L:=splitShore _ _ _
  have l:=h p.E;have f:=h p.F;have d:=u s;have c:=u (!s)
  omega

theorem homeSide (p:Instance)(h:x∈V):x∈shore p.k (x.testBit p.k.val):=by
  exact List.mem_filter.mpr ⟨h,by simp⟩
theorem tip (p:Instance)(w:p.W=0)(q:Q p.E=0)(l:Q p.F≤4)
    (c:p.cut x i)(t:p.E x p.k=true)(u:p.E (step x i) p.k=false):
    p.nils x i=0 ∧ charge (atV p.F x)=1:=by
  have a:=p.flatLimit q l (x.testBit p.k.val)
  have h:=Sites75.one _ (List.filter_sublist.nodup List.nodup_range) x (p.homeSide c.1)
    (fun y=>charge (atV p.F y))
  change charge (atV p.F x)≤shoreQ p.F p.k (x.testBit p.k.val) at h
  have m:=p.demand q c
  have v:=p.smallCross w c
  have n:=p.drop w c t u
  have b:∀d:Fin 5, charge d.val≤2 → d.val=4 ∧ charge d.val=1:=by decide +kernel
  have z:atV p.F x=4 ∧ charge (atV p.F x)=1:=b ⟨atV p.F x,by omega⟩ (show charge (atV p.F x)≤2 by omega)
  omega

theorem unequal (p:Instance)(c:p.cut x i)(d:p.cut y j)(h:p.nils x i=0)
    (k:p.nils y j=0)(n:slot x i≠slot y j):x≠y:=by
  intro t;subst y
  have neq:i≠j:=fun z=>n (by rw [z])
  have v:=p.meetNils c d neq
  omega

theorem tripleBound (l:List Nat)(nd:l.Nodup)(x y z:Nat)(hx:x∈l)(hy:y∈l)(hz:z∈l)
    (xy:x≠y)(xz:x≠z)(yz:y≠z)(f:Nat→Nat):f x+f y+f z≤total l f:=by
  have h:=totalLe l (fun a=>(if a=x then f a else 0)+(if a=y then f a else 0)+
     (if a=z then f a else 0)) f
    (by intro a _;by_cases e:a=x <;>by_cases u:a=y <;>by_cases v:a=z <;>simp_all)
  simpa only [add,pick l nd,if_pos hx,if_pos hy,if_pos hz] using h

theorem flatImpossible (p:Instance)(w:p.W=0)(q:Q p.E=0)(l:Q p.F≤4):False:=by
  obtain ⟨x,i,y,j,c,d,ne⟩:=p.twoCuts
  obtain ⟨z,k,e,nx,ny⟩:=p.third c d
  obtain ⟨u,cu,zu,tu,f₁⟩:=p.orient c (p.crossOne w q c)
  obtain ⟨v,cv,zv,tv,f₂⟩:=p.orient d (p.crossOne w q d)
  obtain ⟨t,ct,zt,tt,f₃⟩:=p.orient e (p.crossOne w q e)
  obtain ⟨a,b⟩:=p.tip w q l cu tu f₁
  obtain ⟨r,s⟩:=p.tip w q l cv tv f₂
  obtain ⟨m,n⟩:=p.tip w q l ct tt f₃
  have uv:=p.unequal cu cv a r (by rwa [zu,zv])
  have ut:=p.unequal cu ct a m (by rwa [zu,zt])
  have vt:=p.unequal cv ct r m (by rwa [zv,zt])
  let f:=u.testBit p.k.val
  have hw:u∈shore p.k f:=p.homeSide cu.1
  have hv:v∈shore p.k f:=by unfold f;rw [p.sameSide w q cu cv];exact p.homeSide cv.1
  have ht:t∈shore p.k f:=by unfold f;rw [p.sameSide w q cu ct];exact p.homeSide ct.1
  have g:=tripleBound (shore p.k f) (List.filter_sublist.nodup List.nodup_range) u v t hw hv ht
    uv ut vt (fun x=>charge (atV p.F x))
  change charge (atV p.F u)+charge (atV p.F v)+charge (atV p.F t)≤shoreQ p.F p.k f at g
  have h:=p.flatLimit q l f
  omega

theorem fourAdds (p:Instance):p.a≤4:=by
  have h:=p.limit
  by_cases t:p.a=5
  · obtain ⟨q,w,v⟩:=p.fiveLimit t
    exact (p.flatImpossible w q (by omega)).elim
  · omega
end Payers77.Instance

namespace Five77
open Core75 Repair75 Bound75
theorem fourAdditions (g r:Graph)(sq:free g)(big:683≤edgeCount g)(k:Axis)
    (keep:agrees g r k)(odd:oddShores r k)(three:delta r g=3):delta g r≤4:=by
  let p:Payers77.Instance:=⟨g,r,k,sq,big,keep,odd,three⟩
  exact p.fourAdds
#print axioms fourAdditions
end Five77

