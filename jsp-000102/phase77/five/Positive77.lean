import Pivot77
namespace Payers77.Instance
open Core75 Fold75 Degree75 Edge76 Budget76 Repair75
set_option maxRecDepth 4800
set_option maxHeartbeats 1200000

def blocks (p : Instance) (x : Nat) (i : Axis) (e : Key) :=
  ∃ d, p.overlap x i d ∧
    (e=slot x d ∨ e=slot (step x i) d ∨ e=slot (step x d) i)

private theorem shifted (x : Nat) (i j d b : Axis) (ne : i ≠ j)
    (h : d ≠ i) : slot (step x i) d ≠ slot (step x j) b := by
  intro eq
  rcases (points _ _ _ _ eq).2 with t | t
  · have q := congrArg (fun y : Nat => y.testBit i.val) t
    simp only [bit, Edge76.stay _ _ _ (Ne.symm ne)] at q
    cases a : x.testBit i.val <;> simp [a] at q
  · have q := congrArg (fun y : Nat => y.testBit i.val) t
    simp only [Edge76.stay _ _ _ h, bit, Edge76.stay _ _ _ (Ne.symm ne)] at q
    cases a : x.testBit i.val <;> simp [a] at q

theorem touches (p : Instance) (u : p.cut x i) (v : p.cut x j) (ne : i ≠ j)
    (first : blocks p x i e) (second : blocks p x j e) : e = slot x e.1 := by
  obtain ⟨d,h,r⟩ := first
  obtain ⟨b,k,s⟩ := second
  have dj : d ≠ j := by
    intro eq; subst d
    have a := h.2.2.1
    rw [v.2.2.2] at a
    contradiction
  have bi : b ≠ i := by
    intro eq; subst b
    have a := k.2.2.1
    rw [u.2.2.2] at a
    contradiction
  rcases r with r | r | r
  · subst e; rfl
  · rcases s with s | s | s
    · rw [s]; rfl
    · exact (shifted x i j d b ne h.1 (r.symm.trans s)).elim
    · exact (dj (congrArg Prod.fst (r.symm.trans s))).elim
  · rcases s with s | s | s
    · rw [s]; rfl
    · exact (bi (congrArg Prod.fst (s.symm.trans r))).elim
    · exact (ne (congrArg Prod.fst (r.symm.trans s))).elim


theorem blocked (p:Instance)(t:p.paid x i e):blocks p x i e:=by
  obtain ⟨d,h,rfl⟩:=t
  exact ⟨d,h,p.aimed x i d⟩

theorem meetingCost (p:Instance)(c:p.cut x i)(d:p.cut x j)(ij:i≠j):
    p.arms x i+p.arms x j+2+(p.E x p.k).toNat ≤ p.a+atV p.E x:=by
  let A:=extras p.g p.r
  let D:=extras p.r p.g
  let f:=Pivot77.localize x (w A)
  have t:=p.overlapCost c d f (by
    intro e ei ej
    have a:=p.touches c d ij (p.blocked ei) (p.blocked ej)
    simp only [f,Pivot77.localize,if_pos a,A,w,(p.buyPaid c ei).2,Bool.toNat_true]
    exact Nat.le_refl _)
  unfold f at t;rw [Pivot77.loc x c.1] at t
  simp only [w,get] at t
  change _≤p.a+atV (on A) x at t
  have s:=Pivot77.spent p x c.1
  change atV (on D) x+atV (on A) x+_≤_ at s
  have h:=Sites75.pair axes Sites75.nodup i j (Sites75.member _) (Sites75.member _) ij (fun v=>(on D x v).toNat)
  change _+_≤atV (on D) x at h
  have v(b:Axis)(t:p.cut x b):on D x b=true:=by
    change (on p.g x b && !p.E x b)=true
    simp [t.2.2.1,t.2.2.2]
  rw [v _ c,v _ d,Bool.toNat_true] at h
  omega

theorem clash (p:Instance)(W:p.W=0)(q:Q p.E=0)(c:p.cut x i)(d:p.cut x j)(ij:i≠j):False:=by
  have f:=p.sumDeg c
  have g:=p.sumDeg d
  have h:=p.crossOne W q c
  have m:=p.crossOne W q d
  have b:=p.price0 q c.1
  have a:=p.price0 q (small _ i c.1)
  have t:=p.price0 q (small _ j d.1)
  have n:=p.meetNils c d ij
  have l:=p.fourAdds
  have price:=p.meetingCost c d ij
  obtain ⟨e,r,s⟩:=p.common c d (by omega)
  have loc:=p.touches c d ij (p.blocked r) (p.blocked s)
  have pay:=p.zeroBuy W (p.buyPaid c r)
  rw [loc,tt] at pay
  have val:p.E x p.k=true:=(Bool.and_eq_true_iff.mp pay).1
  rw [val,Bool.toNat_true] at price
  omega

theorem neighbor (p:Instance)(W:p.W=0)(q:Q p.E=0)(c:p.cut x i)(d:p.cut y j)
    (ux:p.E (step x i) p.k=false)(uy:p.E (step y j) p.k=false)(ne:slot x i≠slot y j):
    ∃ b,step x b=y:=by
  have neq (a b:Nat)(ca:p.cut a i)(cb:p.cut b j)(diff:slot a i≠slot b j):a≠b:=by
    intro h;subst b
    exact p.clash W q ca cb (fun e=>diff (by rw [e]))
  have v₁:=neq x y c d ne
  have v₂:=neq x _ c (p.reverse d) (by rwa [ends])
  have v₃:=neq _ y (p.reverse c) d (by rwa [ends])
  have v₄:=neq _ _ (p.reverse c) (p.reverse d) (by rwa [ends,ends])
  have h:=p.crossOne W q c;have m:=p.crossOne W q d
  have t:=p.demand q c;have u:=p.demand q d;have g:=p.fourAdds
  obtain ⟨A,B,ab,a₁,a₂,b₁,b₂⟩:=p.couple c d (by omega)
  obtain ⟨a,h₁,h₂⟩:=p.located W c ux a₁
  obtain ⟨b,k₁,k₂⟩:=p.located W d uy a₂
  obtain ⟨f,l₁,l₂⟩:=p.located W c ux b₁
  obtain ⟨o,m₁,m₂⟩:=p.located W d uy b₂
  have af:a≠f:=by intro v;rw [v] at h₂;exact ab (h₂.trans l₂.symm)
  have bo:b≠o:=by intro v;rw [v] at k₂;exact ab (k₂.trans m₂.symm)
  obtain ⟨_,b,_,_,_,r,_⟩:=Geometry76.two (List.mem_range.mp c.1) v₁ v₂ v₃ v₄ d.2.2.2 p.odd ab af bo h₁ k₁ l₁ m₁
  exact ⟨b,r⟩

theorem positive (p:Instance):0<Q p.E+p.W:=by
  by_cases w:p.W=0
  case neg=>omega
  by_cases q:Q p.E=0
  case neg=>omega
  obtain ⟨x,i,y,j,c,d,ne⟩:=p.twoCuts
  obtain ⟨z,k,e,nx,ny⟩:=p.third c d
  obtain ⟨u,cu,zu,f₁⟩:=p.tipU w c
  obtain ⟨v,cv,zv,f₂⟩:=p.tipU w d
  obtain ⟨t,ct,zt,f₃⟩:=p.tipU w e
  obtain ⟨a,uv⟩:=p.neighbor w q cu cv f₁ f₂ (by rwa [zu,zv])
  obtain ⟨b,ut⟩:=p.neighbor w q cu ct f₁ f₃ (by rwa [zu,zt])
  obtain ⟨d,vt⟩:=p.neighbor w q cv ct f₂ f₃ (by rwa [zv,zt])
  have loop:step (step u a) d=step u b:=by rw [uv,vt,ut]
  have no:=congrArg Sectors76.label loop
  simp only [Sectors76.other,Bool.not_not] at no
  cases s:Sectors76.label u <;>simp [s] at no
end Payers77.Instance

namespace Five77
open Core75 Repair75 Bound75 Degree75
theorem positive (g r:Graph)(sq:free g)(big:683≤edgeCount g)(k:Axis)
    (keep:agrees g r k)(odd:oddShores r k)(three:delta r g=3):
    0<Q (on r)+Budget76.waste g r k:=by
  let p:Payers77.Instance:=⟨g,r,k,sq,big,keep,odd,three⟩
  exact p.positive
#print axioms positive
end Five77

