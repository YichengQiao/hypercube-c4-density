import Payers77
import Geometry76
import Sectors76

namespace Payers77.Instance
open Core75 Fold75 Degree75 Budget76 Edge76 Repair75
set_option maxHeartbeats 900000
set_option maxRecDepth 5400

theorem price0 (p:Instance)(q:Q p.E=0)(hx:x∈V):5≤atV p.E x:=by
  have a:=Sites75.one V List.nodup_range x hx (fun v=>charge (atV p.E v))
  change _≤Q p.E at a
  have l:∀d:Fin 5,0<charge d.val:=by decide +kernel
  by_cases h:atV p.E x<5
  · have t:0<charge (atV p.E x):=l ⟨_,h⟩
    omega
  · omega

theorem demand (p:Instance)(q:Q p.E=0)(c:p.cut x i):4+p.nils x i≤p.arms x i+p.cross x i:=by
  have s:=p.sumDeg c
  have a:=p.price0 q c.1
  have b:=p.price0 q (small _ i c.1)
  omega

theorem located (p:Instance)(w:p.W=0)(c:p.cut x i)(v:p.E (step x i) p.k=false)
    (u:p.paid x i e):∃d, Geometry76.pays p.r p.k x i d e ∧ e=p.payer x i d:=by
  have t:=p.zeroBuy w (p.buyPaid c u)
  obtain ⟨d,m,k⟩:=u
  refine ⟨d,⟨m.2.1,m.1,m.2.2.1,m.2.2.2,p.forces c m,?_⟩,k⟩
  have l:=p.aimed x i d;rw [←k] at l
  rcases l with a|a|a
  · exact .inl a
  · rw [a,tt] at t
    change (p.E (step x i) p.k && _)=true at t
    simp [v] at t
  · exact .inr a

theorem tipU (p:Instance)(w:p.W=0)(c:p.cut x i):
    ∃y,p.cut y i ∧ slot y i=slot x i ∧ p.E (step y i) p.k=false:=by
  cases t:p.E (step x i) p.k
  · exact ⟨x,c,rfl,t⟩
  have q:=p.smallCross w c
  have u:p.E x p.k=false:=by cases u:p.E x p.k <;>simp_all [cross]
  exact ⟨_,p.reverse c,ends _ _,by rw [twice,u]⟩

theorem axisUU (p:Instance)(w:p.W=0)(c:p.cut x i)(v:p.E (step x i) p.k=false)
    (z:p.E x p.k=false)(u:p.paid x i e):e.1=i:=by
  obtain ⟨_,q,_⟩:=p.located w c v u
  have a:=p.zeroBuy w (p.buyPaid c u)
  rcases q.2.2.2.2.2 with f|f
  · rw [f,tt] at a
    change (p.E x p.k && _)=true at a
    simp [z] at a
  · rw [f];rfl

theorem crossOne (p:Instance)(w:p.W=0)(q:Q p.E=0)(c:p.cut x i):p.cross x i=1:=by
  have z:=p.smallCross w c
  by_cases h:p.cross x i=0
  case neg=>omega
  have u:p.E x p.k=false ∧ p.E (step x i) p.k=false:=by
    cases a:p.E x p.k <;>cases b:p.E (step x i) p.k <;>simp_all [cross]
  obtain ⟨y,j,cy,ny,_⟩:=p.third c c
  obtain ⟨z,d,e,uz⟩:=p.tipU w cy
  have ne:slot x i≠slot z j:=by rwa [e]
  have t:=p.demand q c
  have s:=p.demand q d
  have b:=p.smallCross w d
  have a:=p.limit
  obtain ⟨A,B,ab,a₁,a₂,b₁,b₂⟩:=p.couple c d (by omega)
  obtain ⟨a,h₁,h₂⟩:=p.located w c u.2 a₁
  obtain ⟨b,k₁,k₂⟩:=p.located w d uz a₂
  obtain ⟨f,l₁,l₂⟩:=p.located w c u.2 b₁
  obtain ⟨g,m₁,m₂⟩:=p.located w d uz b₂
  have af:a≠f:=by intro v;rw [v] at h₂;exact ab (h₂.trans l₂.symm)
  by_cases parallel:j=i
  · subst j
    have xz:x≠z:=by intro v;exact ne (by rw [v])
    have xp:x≠step z i:=by intro v;exact ne (by rw [v,ends])
    exact (Geometry76.parallel (List.mem_range.mp c.1) xz xp d.2.2.2 p.odd af h₁ k₁ l₁ m₁).elim
  have hA:=p.axisUU w c u.2 u.1 a₁
  have hB:=p.axisUU w c u.2 u.1 b₁
  have f (a:Key)(o:Axis)(ha:a.1=i)(t:Geometry76.pays p.r p.k z j o a):a=slot z i:=by
    rcases t.2.2.2.2.2 with u|u
    · rw [u] at ha;change o=i at ha;rw [u,ha]
    · rw [u] at ha;exact (parallel ha).elim
  exact (ab ((f _ _ hA k₁).trans (f _ _ hB m₁).symm)).elim

theorem keySide (x:Nat)(i k:Axis)(ik:i≠k):(slot x i).2.testBit k.val=x.testBit k.val:=by
  cases t:x.testBit i.val <;>simp [slot,t,Edge76.stay x i k ik]

theorem payerSide (p:Instance)(c:p.cut x i)(q:p.paid x i e):
    e.2.testBit p.k.val=x.testBit p.k.val:=by
  obtain ⟨b,u,v⟩:=q
  have f:=p.aimed x i b;rw [←v]at f
  rcases f with e|e|e
  · rw [e,keySide x _ _ u.2.1]
  · rw [e,keySide _ _ _ u.2.1,Edge76.stay _ _ _ c.2.1]
  · rw [e,keySide _ _ _ c.2.1,Edge76.stay _ _ _ u.2.1]

theorem sameSide (p:Instance)(w:p.W=0)(q:Q p.E=0)(c:p.cut x i)(d:p.cut y j):
    x.testBit p.k.val=y.testBit p.k.val:=by
  have z:=p.smallCross w c
  have t:=p.demand q c
  have s:=p.demand q d
  have b:=p.smallCross w d
  have a:=p.limit
  obtain ⟨_,u,v⟩:=p.common c d (by omega)
  exact (p.payerSide c u).symm.trans (p.payerSide d v)
#print axioms crossOne
end Payers77.Instance

