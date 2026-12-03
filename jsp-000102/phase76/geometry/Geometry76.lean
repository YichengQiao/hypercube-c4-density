import Edge76
namespace Geometry76
open Core75 Fold75 Bound75 Edge76
set_option maxHeartbeats 900000
def pays (K:Graph)(k:Axis)(x:Nat)(i d:Axis)(a:Key):Prop:=
  d≠k ∧ d≠i ∧ on K x d=true ∧ on K (step x i) d=true ∧ on K (step x d) i=true ∧
  (a=slot x d ∨ a=slot (step x d) i)

theorem back {x y:Nat}{d:Axis}(e:step x d=y):step y d=x:=by rw [←e,twice]
theorem different (x:Nat)(a:Axis): step x a≠x:=by
  intro h
  have z:=bit x a
  rw [h] at z
  cases b:x.testBit a.val <;> simp [b] at z
theorem one {x:Nat}{a b:Axis}(e:step x a=step x b):a=b:=by
  by_cases t:a=b
  · exact t
  have z:=bit x a
  rw [e,stay _ _ _ (Ne.symm t)] at z
  cases h:x.testBit a.val <;> simp [h] at z
theorem diagonal {x:Nat}{a b c:Axis}(ab:a≠b)(e:step (step x a) b=step x c):False:=by
  by_cases t:c=a
  · exact different (step x a) b (by simpa [t] using e)
  have z:=congrArg (fun y:Nat=>y.testBit a.val) e
  simp only [stay _ _ _ (Ne.symm ab),bit,stay _ _ _ t] at z
  cases h:x.testBit a.val <;>simp [h] at z
theorem diamond {x:Nat}{a b c d:Axis}(ab:a≠b)(ac:a≠c)
    (e:step (step x a) b=step (step x c) d):a=d ∧ b=c:=by
  have t:d=a:=by
    by_cases s:d=a
    · exact s
    have z:=congrArg (fun y:Nat=>y.testBit a.val) e
    simp only [stay _ _ _ (Ne.symm ab),bit,stay _ _ _ s,stay _ _ _ (Ne.symm ac)] at z
    cases h:x.testBit a.val <;>simp [h] at z
  rw [t,commute x a b] at e
  exact ⟨t.symm,one (by rw [←twice (step x b) a,e,twice])⟩

theorem common {K:Graph}{k:Axis}{x z:Nat}{i d f:Axis}{a:Key}
    (ne:x≠z)(off:on K z i=false)
    (p:pays K k x i d a)(q:pays K k z i f a):
    step x d=step z f ∨ step x d=step (step z i) f:=by
  obtain ⟨_,di,_,_,onx,h⟩:=p
  obtain ⟨_,fi,_,_,_,u⟩:=q
  rcases h with h|h <;>rcases u with u|u
  all_goals have v:=points _ _ _ _ (h.symm.trans u)
  · rcases v.2 with t|t
    · exact (ne t).elim
    · rw [t,off] at onx;contradiction
  · exact (di v.1).elim
  · exact (fi v.1.symm).elim
  · rcases v.2 with e|e
    · exact .inl e
    · exact .inr ((back e).symm.trans (commute z f i))
theorem sameBit {x z:Nat}{i d f:Axis}(di:d≠i)(fi:f≠i)(e:step x d=step z f):
    x.testBit i.val=z.testBit i.val:=by rw [←stay x d i di, e,stay _ _ _ fi]
theorem side {K:Graph}{k:Axis}{x z:Nat}{i d f:Axis}{a:Key}
    (ne:x≠z)(off:on K z i=false)
    (p:pays K k x i d a)(q:pays K k z i f a):
    let t:=if x.testBit i.val=z.testBit i.val then z else step z i
    step x d=step t f ∧ on K t f=true:=by
  dsimp only
  rcases common ne off p q with h|h
  · rw [if_pos (sameBit p.2.1 q.2.1 h)]
    exact ⟨h,q.2.2.1⟩
  · have v:=sameBit p.2.1 q.2.1 h
    rw [bit] at v
    have w:x.testBit i.val≠z.testBit i.val:=by
      rw [v];cases z.testBit i.val <;> decide
    rw [if_neg w]
    exact ⟨h,q.2.2.2.1⟩
theorem parallel {K:Graph}{k:Axis}{x z:Nat}{i d e f l:Axis}{a b:Key}
    (loc:x<256)(neq:x≠z)(other:x≠step z i)(off:on K z i=false)
    (odd:oddShores K k)(de:d≠e)
    (p:pays K k x i d a)(q:pays K k z i f a)
    (r:pays K k x i e b)(s:pays K k z i l b):False:=by
  let t:=if x.testBit i.val=z.testBit i.val then z else step z i
  have ne:x≠t:=by unfold t;split <;>assumption
  have h:step x d=step t f ∧ on K t f=true:=side neq off p q
  have j:step x e=step t l ∧ on K t l=true:=side neq off r s
  have df:d≠f:=by
    intro eq
    have w:=back h.1
    rw [eq,twice] at w
    exact ne w.symm
  have u:step (step x d) f=step (step x e) l:=by rw [h.1,j.1,twice,twice]
  obtain ⟨d1,e1⟩:=diamond df de u
  subst f
  subst l
  have w:=odd x loc d e de p.1 r.1
  have ha:on K (step x d) e=true:=by rw [h.1,same,h.2]
  have hb:on K (step x e) d=true:=by rw [j.1,same,j.2]
  simp [even,shape,p.2.2.1,r.2.2.1,ha,hb] at w

def mixed (x z:Nat)(j f:Axis)(a:Key):Prop:=
  a=slot x j ∧ (step z f=x ∨ step z f=step x j)

theorem classify {K:Graph}{k:Axis}{x z:Nat}{i j d f:Axis}{a:Key}
    (ne:x≠z)(ij:i≠j)(p:pays K k x i d a)(q:pays K k z j f a):
    (step x d=z ∧ step z f=x) ∨ mixed x z j f a ∨ mixed z x i d a:=by
  rcases p.2.2.2.2.2 with h|h <;>rcases q.2.2.2.2.2 with u|u
  · obtain ⟨t,v|v⟩:=points _ _ _ _ (h.symm.trans u)
    · exact (ne v).elim
    · exact .inl ⟨v,by rw [←t,back v]⟩
  · obtain ⟨t,v⟩:=points _ _ _ _ (h.symm.trans u)
    subst d
    exact .inr (.inl ⟨h,v.imp Eq.symm Eq.symm⟩)
  · obtain ⟨t,v⟩:=points _ _ _ _ (u.symm.trans h)
    subst f
    exact .inr (.inr ⟨u,v.imp Eq.symm Eq.symm⟩)
  · exact (ij (points _ _ _ _ (h.symm.trans u)).1).elim

theorem sameBlock {x z:Nat}{d f j:Axis}{b:Key}
    (s:step z d=x)(df:d≠f)(fj:f≠j)(mix:mixed x z j f b):False:=by
  rcases mix.2 with h|h
  · exact df (one (s.trans h.symm))
  · have e:step (step z f) j=step z d:=by rw [h,twice,s]
    exact diagonal fj e

theorem noLink {K:Graph}{k:Axis}{x z:Nat}{i j d e f l:Axis}{b:Key}
    (ne:x≠z)(ij:i≠j)(de:d≠e)(fl:f≠l)
    (r:pays K k x i e b)(s:pays K k z j l b)
    (t:step x d=z ∧ step z f=x):False:=by
  rcases classify ne ij r s with v|v|v
  · exact de (one (t.1.trans v.1.symm))
  · exact sameBlock t.2 fl s.2.1 v
  · exact sameBlock t.1 de r.2.1 v

theorem adjacent {k:Axis}{x z:Nat}{i j d f:Axis}{a b:Key}
    (other:x≠step z j)(end1:step x i≠z)(end2:step x i≠step z j)
    (ij:i≠j)(dk:d≠k)(fk:f≠k)(fj:f≠j)
    (p:mixed x z j f a)(q:mixed z x i d b):
    ∃l,l≠i ∧ l≠j ∧ l≠k ∧ step x l=z:=by
  have deliver (l:Axis)(lk:l≠k)(hx:step x l=z):
      ∃l,l≠i ∧ l≠j ∧ l≠k ∧ step x l=z:=
    ⟨l,fun e=>end1 (e ▸ hx),fun e=>other (back (e ▸ hx)).symm,lk,hx⟩
  rcases p.2 with h|h
  · exact deliver f fk (back h)
  rcases q.2 with u|u
  · exact deliver d dk u
  have eqn:step (step x j) f=step (step x d) i:=by rw [←h,u,twice,twice]
  by_cases jd:j=d
  · subst d
    exact (end2 (by rw [←twice z i,←u,commute (step x j) i j,twice])).elim
  · exact (ij (diamond (Ne.symm fj) jd eqn).1.symm).elim

theorem two {K:Graph}{k:Axis}{x z:Nat}{i j d e f l:Axis}{a b:Key}
    (loc:x<256)(neq:x≠z)(other:x≠step z j)(end1:step x i≠z)(end2:step x i≠step z j)
    (off:on K z j=false)(odd:oddShores K k)(ab:a≠b)(de:d≠e)(fl:f≠l)
    (p:pays K k x i d a)(q:pays K k z j f a)
    (r:pays K k x i e b)(s:pays K k z j l b):
    i≠j ∧ ∃ c,c≠i ∧ c≠j ∧ c≠k ∧ step x c=z ∧
      ((a=slot x j ∧ b=slot z i) ∨ (b=slot x j ∧ a=slot z i)):=by
  have ij:i≠j:=by
    intro eqn
    subst j
    exact parallel loc neq other off odd de p q r s
  refine ⟨ij,?_⟩
  have pa: mixed x z j f a ∨ mixed z x i d a:=by
    cases classify neq ij p q with
    | inl t=>exact (noLink neq ij de fl r s t).elim
    | inr t=>exact t
  have pb: mixed x z j l b ∨ mixed z x i e b:=by
    cases classify neq ij r s with
    | inl t=>exact (noLink neq ij (Ne.symm de) (Ne.symm fl) p q t).elim
    | inr t=>exact t
  rcases pa with h|h <;>rcases pb with u|u
  · exact (ab (h.1.trans u.1.symm)).elim
  · obtain ⟨c,ci,cj,ck,cz⟩:=adjacent other end1 end2 ij r.1 q.1 q.2.1 h u
    exact ⟨c,ci,cj,ck,cz,.inl ⟨h.1,u.1⟩⟩
  · obtain ⟨c,ci,cj,ck,cz⟩:=adjacent other end1 end2 ij p.1 s.1 s.2.1 u h
    exact ⟨c,ci,cj,ck,cz,.inr ⟨u.1,h.1⟩⟩
  · exact (ab (h.1.trans u.1.symm)).elim
#print axioms two

theorem noThird {K:Graph}{k:Axis}{x z:Nat}{i j d e f l g h:Axis}{a b c:Key}
    (loc:x<256)(neq:x≠z)(other:x≠step z j)(end1:step x i≠z)(end2:step x i≠step z j)
    (off:on K z j=false)(odd:oddShores K k)(ab:a≠b)(de:d≠e)(fl:f≠l)
    (p:pays K k x i d a)(q:pays K k z j f a)
    (r:pays K k x i e b)(s:pays K k z j l b)
    (ac:a≠c)(dg:d≠g)(fh:f≠h)(v:pays K k x i g c)(w:pays K k z j h c):
    b=c:=by
  obtain ⟨ij,_,_,_,_,_,u⟩:=two loc neq other end1 end2 off odd ab de fl p q r s
  obtain ⟨_,_,_,_,_,_,t⟩:=two loc neq other end1 end2 off odd ac dg fh p q v w
  rcases u with u|u <;>rcases t with t|t
  · exact u.2.trans t.2.symm
  · exact (ab (t.2.trans u.2.symm)).elim
  · exact (ab (t.1.trans u.1.symm)).elim
  · exact u.1.trans t.1.symm
#print axioms noThird
end Geometry76
