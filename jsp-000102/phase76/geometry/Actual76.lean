import Charges76
import Geometry76
namespace Actual76
open Core75 Fold75 Edge76 Problem76 Problem76.Instance Budget76 Repair75
set_option maxHeartbeats 1500000

theorem buyTT (p:Instance) (u:p.tight) (b:p.buy e):TT p.r p.k e=true:=by
  have h:=Edge76.le (single e (uncharged p.g p.r p.k e)) (uncharged p.g p.r p.k) (by
    intro t _
    by_cases eqn:t=e <;> simp [single,eqn])
  rw [singles _ b.1] at h
  have v:=u.1
  change sum (uncharged p.g p.r p.k)+_=0 at v
  have w:uncharged p.g p.r p.k e=0:=by omega
  cases q:TT p.r p.k e <;> simp [uncharged,q,b.2] at *

theorem located (p:Instance) (c:p.cut x i)(s:p.sharp x i)(u:p.tight)
    (cx:p.E x p.k=true)(b:p.buy e):
    ∃d,Geometry76.pays p.r p.k x i d e ∧ e=p.payer x i d:=by
  obtain ⟨d,v,ev⟩:=(p.pays c).2 s.2 e b
  have n:=s.1
  unfold cross at n
  have zero:p.E (step x i) p.k=false:=by cases t:p.E (step x i) p.k <;>simp [t,cx] at *
  have tt1:=buyTT p u b
  refine ⟨d,⟨v.2.1,v.1,v.2.2.1,v.2.2.2,p.forces c v,?_⟩,ev⟩
  have a:target x i d e:=by rw [ev];exact p.aimed x i d
  rcases a with a|a|a
  · exact .inl a
  · change on p.r (step x i) p.k=false at zero
    simp [a,tt,zero] at tt1
  · exact .inr a

theorem pair {a b:Key} (p:Instance) (c:p.cut x i)(d:p.cut z j)(n:disjoint x i z j)
    (cx:p.E x p.k=true)(dz:p.E z p.k=true)(ha:p.buy a)(hb:p.buy b)(ne:a≠b):
    i≠j ∧ ∃m,m≠i ∧ m≠j ∧ m≠p.k ∧ step x m=z ∧
      ((a=slot x j ∧ b=slot z i) ∨ (b=slot x j ∧ a=slot z i)):=by
  obtain ⟨t,k,l,_⟩:=p.separated c d n
  obtain ⟨d1,v,a1⟩:=located p c k.1 t cx ha
  obtain ⟨d2,w,b1⟩:=located p c k.1 t cx hb
  obtain ⟨f1,u,a2⟩:=located p d l.1 t dz ha
  obtain ⟨f2,r,b2⟩:=located p d l.1 t dz hb
  have de:d1≠d2:=by intro e;rw [e] at a1;exact ne (a1.trans b1.symm)
  have fl:f1≠f2:=by intro e;rw [e] at a2;exact ne (a2.trans b2.symm)
  exact Geometry76.two (List.mem_range.mp c.1) n.1 n.2.1 n.2.2.1 n.2.2.2
    d.2.2.2 p.odd ne de fl v u w r

theorem identification {a:Key} (p:Instance)(c:p.cut x i)(s:p.sharp x i)(e:p.buy a)
    (ji:j≠i)(t:target x i j a):p.overlap x i j:=by
  obtain ⟨d,h,v⟩:=(p.pays c).2 s.2 a e
  have q:target x i d a:=by rw [v];exact p.aimed x i d
  rwa [tag x i d j a h.1 ji q t] at h

theorem form (p:Instance) (c:p.cut x i)(d:p.cut z j)(n:disjoint x i z j)
    (cx:p.E x p.k=true)(dz:p.E z p.k=true)(lo:2≤p.a):
    p.a=2 ∧ ∃ m, i≠j ∧ i≠m ∧ j≠m ∧ m≠p.k ∧ step x m=z ∧
      p.buy (slot x j) ∧ p.buy (slot z i) ∧
      p.overlap x i j ∧ p.overlap x i m ∧ p.overlap z j i ∧ p.overlap z j m:=by
  obtain ⟨a,va,_,sa⟩:=second (extras p.g p.r) (slot x i) (good x i c.1) lo
  obtain ⟨b,vb,ba,sb⟩:=second (extras p.g p.r) a va lo
  have ha:p.buy a:=⟨va,sa⟩
  have hb:p.buy b:=⟨vb,sb⟩
  obtain ⟨ij,m,mi,mj,mk,e,perm⟩:=pair p c d n cx dz ha hb (Ne.symm ba)
  have buys:p.buy (slot x j) ∧ p.buy (slot z i):=by
    rcases perm with t|t
    · rw [←t.1,←t.2];exact ⟨ha,hb⟩
    · rw [←t.1,←t.2];exact ⟨hb,ha⟩
  have only (o:Key)(h:p.buy o):o=slot x j ∨ o=slot z i:=by
    by_cases f:o=slot x j
    · exact .inl f
    obtain ⟨_,_,_,_,_,_,t⟩:=pair p c d n cx dz h buys.1 f
    rcases t with t|t
    · exact .inl t.1
    · exact .inr t.2
  have total:=Edge76.le (w (extras p.g p.r)) (fun t=>single (slot x j) 1 t+single (slot z i) 1 t) (by
    intro t vt
    cases h:value (extras p.g p.r) t
    · simp [w,h]
    · have g:=only t ⟨vt,h⟩
      simp only [w,h,Bool.toNat_true]
      rcases g with k|k <;>simp [k,single] <;>omega)
  rw [Edge76.plus,singles _ buys.1.1,singles _ buys.2.1] at total
  change p.a≤1+1 at total
  obtain ⟨_,k,l,_⟩:=p.separated c d n
  refine ⟨by omega,m,ij,Ne.symm mi,Ne.symm mj,mk,e,buys.1,buys.2,
    identification p c k.1 buys.1 (Ne.symm ij) (.inl rfl),
    identification p c k.1 buys.2 mi (.inr (.inr ?_)),
    identification p d l.1 buys.2 ij (.inl rfl),
    identification p d l.1 buys.1 mj (.inr (.inr ?_))⟩
  · rw [e]
  · rw [Geometry76.back e]
#print axioms form
end Actual76
