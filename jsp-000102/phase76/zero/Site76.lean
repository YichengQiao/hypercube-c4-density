import Field76
import Terminal176
namespace Terminal276
open Core75 Fold75 Degree75 Bound75 Sites75 Field76 Terminal176
set_option maxRecDepth 5500
set_option maxHeartbeats 800000

structure Site (E:Lab) (k i j m:Axis) (x:Nat) : Prop where
  ti:E x k=true
  ui:E (step x i) k=false
  no:E x i=false
  full:solid (shape E k j x)=1
  ly:E (step x i) j=true
  bridge:E x m=true
  lyM:E (step x i) m=true
  upM:E (step x k) m=false
  arms:∀ b,b≠k→b≠i→b≠j→b≠m→E x b≠E (step x i) b
  disagree:∀ b,b≠k→b≠i→b≠j→b≠m→E (step x b) k=true→E x b≠E (step x k) b
  nonempty:∀ b,b≠k→b≠i→b≠j→b≠m→twin (shape E k i (step x b))=0
  dx:atV E x=5
  dy:atV E (step x i)=4
  ux:atV E (step x k)=6
  uy:5≤atV E (step (step x i) k)
  fx:4≤atV (fold E k) x
  fux:4≤atV (fold E k) (step x k)
  together:atV (fold E k) x+atV (fold E k) (step x k)=9
  fy:5≤atV (fold E k) (step x i)
  fuy:5≤atV (fold E k) (step (step x i) k)
  dj:atV E (step x j)=6
  fj:atV (fold E k) (step x j)=5
  normals:∀ b,b≠k→b≠i→b≠j→b≠m→5≤atV E (step x b) ∧
     5≤atV (fold E k) (step x b) ∧ atV (fold E k) (step x b)≤6

structure Ax (k i j m:Axis):Prop where
  ik:i≠k
  jk:j≠k
  mK:m≠k
  ij:i≠j
  im:i≠m
  jm:j≠m

def R (k i j m:Axis):=(H k).filter (fun b=>decide (b≠i∧b≠j∧b≠m))
theorem other {b k i j m:Axis}(hb:b∈R k i j m):b≠k∧b≠i∧b≠j∧b≠m:=
  ⟨HM.mp (List.mem_filter.mp hb).1,of_decide_eq_true (List.mem_filter.mp hb).2⟩
theorem sep {k i j m:Axis}(ax:Ax k i j m)(f:Axis→Nat):
    total (R k i j m) f+f i+f j+f m=total (H k) f:=by
  have ij:=ax.ij;have im:=ax.im;have jm:=ax.jm
  have v(b:Axis):(if decide (b≠i ∧ b≠j ∧ b≠m) then f b else 0)+
    (if b=i then f b else 0)+(if b=j then f b else 0)+(if b=m then f b else 0)=f b:=by
    by_cases a:b=i <;>by_cases c:b=j <;>by_cases d:b=m <;>simp_all
  have z:=totalCong (H k) _ _ (fun b _=>v b)
  simp only [add,pick (H k) (HN k),if_pos (HM.mpr ax.ik),if_pos (HM.mpr ax.jk),if_pos (HM.mpr ax.mK)] at z
  unfold R;rw [filtered];exact z
theorem four {k i j m:Axis}(ax:Ax k i j m):(R k i j m).length=4:=by
  have v:=sep ax (fun _=>1)
  simp only [const,HL] at v
  omega

variable {E:Lab}{k i j m:Axis}{x:Nat}
def z (R:List Axis)(E:Lab)(x:Nat):=total R (fun b=>(E x b).toNat)
def u (R:List Axis)(E:Lab)(k:Axis)(x:Nat):=total R (fun b=>(E (step x b) k).toNat)

theorem away (ax:Ax k i j m)(h:Site E k i j m x)(od:Odd E k x)(b:Axis)(hb:b∈R k i j m):
    E (step x b) i=false:=by
  obtain ⟨bk,bi,bj,bm⟩:=other hb
  have l:=od i (HM.mpr ax.ik) b (HM.mpr bk) (Ne.symm bi)
  have c:=h.arms b bk bi bj bm
  have t:∀ a b d:Bool,even (false,d,a,b)=false → a≠b → d=false:=by decide +kernel
  simp only [shape,h.no] at l
  exact t _ _ _ l c

theorem allow (ax:Ax k i j m)(h:Site E k i j m x)(od:Odd E k x)(ou:Odd E k (step x k))
    (b:Axis)(hb:b∈R k i j m):
    Arm75.allowed (E (step x k) i) (arm E k i x b):=by
  obtain ⟨bk,bi,bj,bm⟩:=other hb
  constructor
  · exact h.disagree b bk bi bj bm
  intro t v
  change E (step x b) k=true at t
  change E (step (step x i) b) k=true at v
  have p:=h.nonempty b bk bi bj bm
  simp only [shape,t,commute x b i,v,away ax h od b hb] at p
  have l:∀ a:Bool,twin (true,true,false,a)=0 → a=true:=by decide +kernel
  have q:E (step (step x b) k) i=true:=l _ p
  have w:=ou i (HM.mpr ax.ik) b (HM.mpr bk) (Ne.symm bi)
  simp only [shape,commute x k b,commute x k i,q] at w
  have e:∀ a b c:Bool,even (c,true,a,b)=false → xor (xor a b) c=false:=by decide +kernel
  exact e _ _ _ w

theorem rule (st:steady E)(h:Site E k i j m x)(b:Axis)(hb:b∈R k i j m):
    let y:=step x i
    let X:=step x k
    let Y:=step y k
    let F:=fold E k
    E y b=(!E x b) ∧
    F x b=xor (E x b) (E (step x b) k) ∧
    F y b=xor (!E x b) (!E (step y b) k) ∧
    F X b=xor (E X b) (E (step x b) k) ∧
    F Y b=xor (E Y b) (!E (step y b) k):=by
  obtain ⟨bk,bi,bj,bm⟩:=other hb
  have n:=h.arms b bk bi bj bm
  have g:∀ a b:Bool,a≠b→(!a)=b:=by decide +kernel
  have eq:=g _ _ n
  simp [foldArm E k b _ bk,st x k,st (step x i) k,upperJoin E st,h.ti,h.ui,eq]

theorem fullBits (h:Site E k i j m x):E (step x j) k=true ∧ E x j=true ∧ E (step x k) j=true:=by
  have v:∀ a b c d:Bool,solid (a,b,c,d)=1→b=true ∧ c=true ∧ d=true:=by decide +kernel
  exact v _ _ _ _ h.full

theorem weigh (ax:Ax k i j m)(st:steady E)(h:Site E k i j m x)
    (od:Odd E k x)(ou:Odd E k (step x k)):
    let W:=R k i j m
    let y:=step x i
    let X:=step x k
    let Y:=step y k
    let F:=fold E k
    let bit:=E X i
    z W E Y+z W F y+z W F Y+(if bit then z W E X+z W F x else 0)≤
       (if bit then z W F X else z W E y)+8+4*bit.toNat:=by
  dsimp only
  have nat (b:Bool):Arm75.val b=b.toNat:=by cases b <;>rfl
  have q(b:Axis)(hb:b∈R k i j m):
      (E (step (step x i) k) b).toNat+(fold E k (step x i) b).toNat+
      (fold E k (step (step x i) k) b).toNat+
      (if E (step x k) i then (E (step x k) b).toNat+(fold E k x b).toNat else 0)≤
      (if E (step x k) i then (fold E k (step x k) b).toNat else (E (step x i) b).toNat)+2+(E (step x k) i).toNat:=by
    have v:=Arm75.one _ _ (allow ax h od ou b hb)
    obtain ⟨p,q,t,w,n⟩:=rule st h b hb
    simp only [Arm75.positive,Arm75.negative,arm,nat] at v
    rw [p,q,t,w,n]
    exact v
  have v:=totalLe _ _ _ q
  cases c:E (step x k) i <;>simp only [c,Bool.false_eq_true,↓reduceIte,add,const,four ax,z] at v ⊢ <;>exact v

structure Info (E:Lab) (k i j m:Axis)(x:Nat):Prop where
  bit:E (step x k) i=true
  dx:atV (fold E k) x=4
  p:z (R k i j m) E x=2
  f:z (R k i j m) (fold E k) x=3
  g:z (R k i j m) (fold E k) (step x i)+2=atV (fold E k) (step x i)
  hi:4≤z (R k i j m) E (step (step x i) k)+z (R k i j m) (fold E k) (step (step x i) k)

theorem info (ax:Ax k i j m)(st:steady E)(h:Site E k i j m x)
    (g:Site E k j i m (step x m)) (od:Odd E k x)(ou:Odd E k (step x k)):
    Info E k i j m x:=by
  let y:=step x i
  let X:=step x k
  let Y:=step y k
  let F:=fold E k
  let bit:=E X i
  let w:=E Y j
  let t:=E (step y j) k
  let wp:=xor w (!t)
  have up(x:Nat)(b:Axis):E (step (step x k) b) k=E (step x b) k:=upperJoin E st k b x
  obtain ⟨tx,lx,top⟩:=fullBits h
  obtain ⟨ty,_,br⟩:=fullBits g
  have tm:E (step y m) k=true:=by unfold y;rw [commute];exact ty
  have uj:E Y m=bit:=by
    have b:∀ a b:Bool,even (a,true,false,b)=false → b=a:=by decide +kernel
    have a:=ou i (HM.mpr ax.ik) m (HM.mpr ax.mK) ax.im
    simp only [shape,commute x k m,commute x k i,br,h.upM] at a
    exact b _ _ a
  have ll:E y i=false:=(st x i).trans h.no
  have uu:E Y i=bit:=by unfold Y y bit X;rw [commute,st]
  have sx:E X k=true:=(st x k).trans h.ti
  have sy:E Y k=false:=(st y k).trans h.ui
  have t₁:E (step X i) k=false:=(up x i).trans h.ui
  have t₂:E (step X j) k=true:=(up x j).trans tx
  have t₃:E (step X m) k=true:=(up x m).trans g.ti
  have s₁:E (step y i) k=true:=by rw [show step y i=x from twice x i];exact h.ti
  have s₂:E (step Y i) k=true:=(up y i).trans s₁
  have s₃:E (step Y j) k=t:=up y j
  have s₄:E (step Y m) k=true:=(up y m).trans tm
  have uy:E y k=false:=h.ui
  have ly:E y j=true:=h.ly
  have lm:E y m=true:=h.lyM
  have lyj:E (step y j) k=t:=rfl
  have xx:E X i=bit:=rfl
  have xxj:E X j=true:=top
  have xxm:E X m=false:=h.upM
  have yy:E Y j=w:=rfl
  let count:=z (R k i j m)
  have tally (L:Lab)(t:Nat):count L t+(L t i).toNat+(L t j).toNat+(L t m).toNat+(L t k).toNat=atV L t:=by
    have a:=sep ax (fun b=>(L t b).toNat)
    have c:=HV L k t
    change count L t+_+_+_=degH L k t at a
    omega
  have ft (t:Nat):F t k=E t k:=by simp [F,fold]
  have fa (t:Nat)(b:Axis)(bk:b≠k):F t b=xor (E t b)
        (if E t k then E (step t b) k else !(E (step t b) k)):=foldArm E k b t bk
  have px:=tally E X
  have py:=tally E Y
  have qx:=tally F X
  have qy:=tally F Y
  have p₁:=tally E x
  have p₂:=tally E y
  have fx:=tally F x
  have fy:=tally F y
  have v:∀b:Bool,xor true (!b)=b:=by decide +kernel
  simp only [ft,fa _ i ax.ik,fa _ j ax.jk,fa _ m ax.mK,sx,sy,xx,uu,uj,uy,ll,ly,lm,h.ti,h.ui,h.no,
     h.bridge,g.ti,tm,xxj,xxm,yy,lx,tx,t₁,t₂,t₃,s₁,s₂,s₃,s₄,lyj,Bool.false_eq_true,↓reduceIte,
     Bool.not_true,Bool.xor_false,Bool.xor_true,Bool.not_false,v,Bool.toNat_true,Bool.toNat_false,
     Nat.add_zero] at px py qx qy p₁ p₂ fx fy
  have xx₁:atV E X=6:=h.ux
  have xy₁:5≤atV E Y:=h.uy
  have ax₁:atV E x=5:=h.dx
  have ay₁:atV E y=4:=h.dy
  have bx₁:4≤atV F x:=h.fx
  have by₁:5≤atV F y:=h.fy
  have xy₂:5≤atV F Y:=h.fuy
  have c:atV F x+atV F X=9:=h.together
  have cost:count E Y+count F y+count F Y+(if bit then count E X+count F x else 0)≤
       (if bit then count F X else count E y)+8+4*bit.toNat:=weigh ax st h od ou
  have bounds:∀ w t:Bool,w.toNat+(xor w (!t)).toNat≤1+t.toNat:=by decide +kernel
  have n:=bounds w t;have q:=Bool.toNat_le t
  have claim:bit=true ∧ atV F x=4 ∧ count E x=2 ∧ count F x=3 ∧ count F y+2=atV F y ∧
      4≤count E Y+count F Y:=by
    cases a:bit <;>simp only [a,Bool.false_eq_true,↓reduceIte,Bool.toNat_true,Bool.toNat_false,
       true_and,false_and] at px py qx qy cost ⊢ <;> omega
  obtain ⟨a,b,c,d,e,f⟩:=claim
  exact ⟨a,b,c,d,e,f⟩

theorem singleton (ax:Ax k i j m)(st:steady E)(h:Site E k i j m x)
    (q:Info E k i j m x)(od:Odd E k x)(ou:Odd E k (step x k)):
    u (R k i j m) E k x=1 ∧ ∀b∈R k i j m,E x b=true → E (step x b) k=false:=by
  let W:=R k i j m
  let y:=step x i
  let Y:=step y k
  let F:=fold E k
  let n:=fun b=>(!E x b && !E (step x b) k).toNat
  let t:=fun b=>(E x b && E (step x b) k).toNat
  have going(b:Axis)(hb:b∈W):
      (E Y b).toNat+(F Y b).toNat+(F y b).toNat ≤ 1+(E x b).toNat+2*n b ∧
      (E (step x b) k).toNat+2*n b+(F x b).toNat+(E x b).toNat=2 ∧
      (F x b).toNat+2*t b=(E x b).toNat+(E (step x b) k).toNat:=by
    have rule₁:=rule st h b hb
    have a:=allow ax h od ou b hb
    rw [q.bit] at a
    have check:∀ X B C u v:Bool,Arm75.allowed true ⟨X,B,C,u,v⟩ →
        C.toNat+(xor C (!v)).toNat+(xor (!X) (!v)).toNat≤1+X.toNat+2*(!X && !u).toNat ∧
        u.toNat+2*(!X && !u).toNat+(xor X u).toNat+X.toNat=2 ∧
        (xor X u).toNat+2*(X && u).toNat=X.toNat+u.toNat:=by unfold Arm75.allowed;decide +kernel
    unfold F Y y
    rw [rule₁.2.1,rule₁.2.2.1,rule₁.2.2.2.2]
    exact check _ _ _ _ _ a
  have w:=totalLe W _ _ (fun b hb=>(going b hb).1)
  have m₁:=totalCong W _ _ (fun b hb=>(going b hb).2.1)
  have m₂:=totalCong W _ _ (fun b hb=>(going b hb).2.2)
  have len:W.length=4:=four ax
  simp only [add,const,scale,len] at w m₁ m₂
  change z W E Y+z W F Y+z W F y≤4+z W E x+2*total W n at w
  change u W E k x+2*total W n+z W F x+z W E x=8 at m₁
  change z W F x+2*total W t=z W E x+u W E k x at m₂
  have p:z W E x=2:=q.p
  have f:z W F x=3:=q.f
  have g:z W F y+2=atV F y:=q.g
  have d:5≤atV F y:=h.fy
  have l:4≤z W E Y+z W F Y:=q.hi
  have f₁:u W E k x=1:=by omega
  refine ⟨f₁,?_⟩
  intro b hb yes
  have t₁:=one W (List.filter_sublist.nodup (HN k)) b hb t
  have t₂:t b=0:=by omega
  simp [t,yes] at t₂
  exact t₂
end Terminal276

