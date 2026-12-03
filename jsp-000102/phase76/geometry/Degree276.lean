import Actual76
import Tight76
namespace Degree276
open Core75 Fold75 Degree75 Problem76 Problem76.Instance Edge76 Charges76
set_option maxHeartbeats 2000000
set_option maxRecDepth 3500
structure Data (p:Instance) (x:Nat) (i j m:Axis) : Prop where
  dx : atV p.E x=5
  dy : atV p.E (step x i)=4
  ux : atV p.E (step x p.k)=6
  uy : 5≤atV p.E (step (step x i) p.k)
  fx : 4≤atV p.F x
  fux : 4≤atV p.F (step x p.k)
  together : atV p.F x+atV p.F (step x p.k)=9
  fy : 5≤atV p.F (step x i)
  fuy : 5≤atV p.F (step (step x i) p.k)
  dj : atV p.E (step x j)=6
  fj : atV p.F (step x j)=5
  normals : ∀ b, b≠p.k → b≠i → b≠j → b≠m →
    5≤atV p.E (step x b) ∧ 5≤atV p.F (step x b) ∧ atV p.F (step x b)≤6

theorem other (k:Axis){t s:Nat}(b:t.testBit k.val=s.testBit k.val):step t k≠s:=by
  intro h
  have c:=bit t k
  rw [h,b] at c
  cases r:s.testBit k.val <;>simp [r] at c
theorem unstep {x z:Nat}(k:Axis)(e:step x k=step z k):x=z:=by
  rw [←twice x k,e,twice]
theorem gain (p:Instance)(t:p.tight)(hx:x∈V)(b:p.buy (slot x j)):
    atV p.F x+atV p.F (step x p.k)+2≤atV p.E x+atV p.E (step x p.k):=by
  have h: p.R x j=true:=(get _ _ _).symm.trans b.2
  have l:=Sites75.one axes Sites75.nodup j (Sites75.member j) (fun d=>(p.R x d).toNat)
  change (p.R x j).toNat≤atV p.R x at l
  rw [h] at l
  change 1≤atV p.R x at l
  have w:=p.paidTT t _ b
  rw [Budget76.tt,Bool.and_eq_true]at w
  have v:=p.losses t x hx w.1
  omega
theorem cost (p:Instance) (t:p.tight) (v:p.a=2): Q p.F≤2:=by
  have b:=Budget76.cost p.g p.r p.sq p.k p.keep p.odd
  change 24*edgeCount p.g+12*p.a+7*Q p.E+Q p.F+12*p.W≤_ at b
  have h:=p.large
  have s:=p.two
  have q:=t.2
  omega

theorem rates (E:Lab)(x:Nat):5≤atV E x+q E x:=(num E x).1
theorem contribution (p:Instance) (t:p.tight) (c:p.cut x i)(h:p.detail x i)
    (s:normal p.E (step x p.k))(b:p.buy (slot x j)):
    1≤q p.F x+q p.F (step x p.k):=by
  have a:=gain p t c.1 b
  have d:=h.2.2.1
  have e:=s.2
  have f:=rates p.F x
  have l:=rates p.F (step x p.k)
  omega
theorem values (p:Instance) (t:p.tight) (c:p.cut x i)(h:p.detail x i)
    (s:normal p.E (step x p.k))(b:p.buy (slot x j))
    (v:p.a=2)(r:q p.F x+q p.F (step x p.k)≤1):
    atV p.E x=5 ∧ atV p.E (step x i)=4 ∧ atV p.E (step x p.k)=6 ∧
    4≤atV p.F x ∧ 4≤atV p.F (step x p.k) ∧ atV p.F x+atV p.F (step x p.k)=9:=by
  have a:=gain p t c.1 b
  have d:=h.2.2.1
  have e:=s.2
  have f:=rates p.F x
  have l:=rates p.F (step x p.k)
  have m:=p.sumDeg c
  rw [h.1.1,h.1.2,h.2.1,v] at m
  omega
theorem prices (p:Instance)(c:p.cut x i)(d:p.cut z j)(n:disjoint x i z j)
    (val:p.a=2)(shore:x.testBit p.k.val=z.testBit p.k.val)
    (buyX:p.buy (slot x j))(buyZ:p.buy (slot z i)):
    (∀ y, y∈V → y.testBit p.k.val=x.testBit p.k.val → normal p.E (step y p.k)) ∧
    (∀ y, y∈V → y.testBit p.k.val=x.testBit p.k.val → y≠x → y≠z →
        normal p.F y ∧ normal p.F (step y p.k)) ∧
      q p.F x+q p.F (step x p.k)≤1:=by
  obtain ⟨t,a,b,w⟩:=p.separated c d n
  have ou (y:Nat)(hy:y∈V)(sh:y.testBit p.k.val=x.testBit p.k.val):normal p.E (step y p.k):=by
    have k1:=other p.k sh
    have k2:=other p.k (sh.trans (Edge76.stay x i p.k c.2.1).symm)
    have k3:=other p.k (sh.trans shore)
    have k4:=other p.k ((sh.trans shore).trans (Edge76.stay z j p.k d.2.1).symm)
    apply Charges76.clean _ _ (nodup n) (p.legal c d) (Nat.le_of_eq w) _ (small _ _ hy)
    simp [four,k1,k2,k3,k4]
  have r1:=contribution p t c a (ou _ c.1 rfl) buyX
  have r2:=contribution p t d b (ou _ d.1 shore.symm) buyZ
  have c1:disjoint x p.k z p.k:=⟨n.1,Ne.symm (other p.k shore.symm),other p.k shore,
    fun e=>n.1 (unstep p.k e)⟩
  have c2:∀ y∈four x p.k z p.k,y∈V:=by
    simp [four,c.1,d.1,small x p.k c.1,small z p.k d.1]
  have w2:=Charges76.bound p.F _ (nodup c1) c2
  have w3:=cost p t val
  have w4:total (four x p.k z p.k) (q p.F)=
      q p.F x+q p.F (step x p.k)+q p.F z+q p.F (step z p.k):=by
    simp [four,total,Nat.add_assoc]
  have c3:Q p.F≤total (four x p.k z p.k) (q p.F):=by omega
  refine ⟨ou,?_,by omega⟩
  intro y hy sh ne nz
  have go:=Charges76.clean p.F _ (nodup c1) c2 c3
  have s1:=other p.k sh
  have s2:=other p.k (sh.trans shore)
  have s3:=Ne.symm (other p.k sh.symm)
  have s4:=Ne.symm (other p.k (sh.trans shore).symm)
  have s5:step y p.k≠step x p.k:=fun z=>ne (unstep p.k z)
  have s6:step y p.k≠step z p.k:=fun z=>nz (unstep p.k z)
  exact ⟨go y hy (by simp [four,ne,nz,s3,s4]),
    go _ (small y p.k hy) (by simp [four,s1,s2,s5,s6])⟩

theorem doubleNormal (p:Instance)(u:normal p.E y)(v:normal p.E (step y p.k))
    (r:normal p.F y)(s:normal p.F (step y p.k))(t:p.tight)(h:y∈V)(b:p.buy (slot y j)):
    atV p.E y=6 ∧ atV p.F y=5:=by
  have c:=gain p t h b
  unfold Charges76.normal at u v r s
  omega
theorem measured (p:Instance)(c:p.cut x i)(d:p.cut z j)(n:disjoint x i z j)
    (_cx:p.E x p.k=true)(_dz:p.E z p.k=true)(val:p.a=2)
    (ij:i≠j)(_im:i≠m)(jm:j≠m)(mk:m≠p.k)(eq:step x m=z)
    (buyX:p.buy (slot x j))(buyZ:p.buy (slot z i)):Data p x i j m:=by
  obtain ⟨t,xi,_,full⟩:=p.separated c d n
  have sh:x.testBit p.k.val=z.testBit p.k.val:=by rw [←eq,Edge76.stay x m p.k mk]
  obtain ⟨ou,fo,smallCost⟩:=prices p c d n val sh buyX buyZ
  obtain ⟨dx,dy,ux,fx,fux,together⟩:=values p t c xi (ou _ c.1 rfl) buyX val smallCost
  have uy:= (ou _ (small x i c.1) (Edge76.stay x i p.k c.2.1)).1
  have yy:=fo _ (small x i c.1) (Edge76.stay x i p.k c.2.1) (Geometry76.different x i) n.2.2.1
  have near (b:Axis)(bk:b≠p.k)(bi:b≠i)(bm:b≠m):
      normal p.E (step x b) ∧ normal p.F (step x b) ∧ normal p.F (step (step x b) p.k):=by
    have loc:=small x b c.1
    have v1:=Geometry76.different x b
    have v2:step x b≠step x i:=fun h=>bi (Geometry76.one h)
    have v3:step x b≠z:=fun h=>bm (Geometry76.one (h.trans eq.symm))
    have v4:step x b≠step z j:=by
      intro h
      rw [←eq] at h
      exact Geometry76.diagonal (Ne.symm jm) h.symm
    have g:=Charges76.clean _ _ (nodup n) (p.legal c d) (Nat.le_of_eq full) _ loc
      (by simp [four,v1,v2,v3,v4])
    exact ⟨g,fo _ loc (Edge76.stay x b p.k bk) v1 v3⟩
  obtain ⟨v,r,s⟩:=near j d.2.1 (Ne.symm ij) jm
  have buyJ:p.buy (slot (step x j) j):=by rw [ends];exact buyX
  obtain ⟨dj,fj⟩:=doubleNormal p v (ou _ (small x j c.1) (Edge76.stay x j p.k d.2.1))
     r s t (small x j c.1) buyJ
  refine ⟨dx,dy,ux,uy,fx,fux,together,yy.1.1,yy.2.1,dj,fj,?_⟩
  intro b bk bi _ bm
  have z:=near b bk bi bm
  exact ⟨z.1.1,z.2.1.1,z.2.1.2⟩
#print axioms measured
end Degree276
