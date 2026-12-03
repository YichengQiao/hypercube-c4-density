import Sites75
import Arm75
namespace Terminal176
open Core75 Fold75 Degree75 Bound75 Sites75
set_option maxRecDepth 5000
set_option maxHeartbeats 400000

structure Data (E:Lab) (k i j:Axis) (x:Nat) : Prop where
  ti:E x k=true
  ui:E (step x i) k=false
  no:E x i=false
  full:solid (shape E k i (step x j))=1
  lx:E x j=true
  ly:E (step x i) j=true
  arms:∀ b,b≠k → b≠i → b≠j → E x b≠E (step x i) b
  disagree:∀ b,b≠k → E (step x b) k=true → E x b≠E (step x k) b
  nonempty:∀ b,b≠k → b≠i → b≠j → twin (shape E k i (step x b))=0
  dx:atV E x=4
  dy:atV E (step x i)=4
  ux:atV E (step x k)≤6
  uy:5≤atV E (step (step x i) k)
  fx:5≤atV (fold E k) x
  fy:5≤atV (fold E k) (step x i)
  fux:5≤atV (fold E k) (step x k)
  fuy:5≤atV (fold E k) (step (step x i) k)

def rest (k i j:Axis):=axes.filter (fun b=>decide (b≠k∧b≠i∧b≠j))
theorem remaining {k i j b:Axis}(hb:b∈rest k i j):b≠k ∧ b≠i ∧ b≠j:=by
  exact of_decide_eq_true (List.mem_filter.mp hb).2

theorem remove3 (k i j:Axis)(ik:i≠k)(jk:j≠k)(ij:i≠j)(f:Axis→Nat):
    total (rest k i j) f+f k+f i+f j=total axes f:=by
  have v(b:Axis):(if decide (b≠k ∧ b≠i ∧ b≠j) then f b else 0)+
    (if b=k then f b else 0)+(if b=i then f b else 0)+(if b=j then f b else 0)=f b:=by
    by_cases a:b=k <;>by_cases c:b=i <;>by_cases d:b=j <;>simp_all
  have z:=totalCong axes _ _ (fun b _=>v b)
  simp only [add,pick axes nodup,if_pos (member k),if_pos (member i),if_pos (member j)] at z
  unfold rest;rw [filtered];exact z

theorem foldArm (E:Lab)(k b:Axis)(x:Nat)(bk:b≠k):
    fold E k x b=xor (E x b) (if E x k then E (step x b) k else !(E (step x b) k)):=by
  simp only [fold,if_neg bk]
  cases E x b <;>cases E x k <;>cases E (step x b) k <;>rfl

theorem upperJoin (E:Lab)(st:steady E)(k b:Axis)(x:Nat):
    E (step (step x k) b) k=E (step x b) k:=by rw [commute,st]

theorem balanced {E:Lab}{k i j:Axis}{x:Nat}(st:steady E)(h:Data E k i j x):
    atV E (step x k)=6 ∧ atV (fold E k) (step x k)=5:=by
  have go(b:Axis):(fold E k x b).toNat+(fold E k (step x k) b).toNat=
      (E x b).toNat+(E (step x k) b).toNat:=by
    by_cases bk:b=k
    · simp [fold,bk]
    simp only [foldArm E k b _ bk,st x k,h.ti,upperJoin E st,↓reduceIte]
    cases u:E (step x b) k
    · simp
    · have d:=h.disagree b bk u
      cases l:E x b <;>cases v:E (step x k) b <;>simp_all
  have a:=totalCong axes _ _ (fun b _=>go b)
  simp only [add] at a
  change atV (fold E k) x+atV (fold E k) (step x k)=atV E x+atV E (step x k) at a
  have t:=h.dx;have u:=h.ux;have v:=h.fx;have w:=h.fux
  omega

def arm (E:Lab) (k i:Axis)(x:Nat)(b:Axis):Arm75.Arm :=
  ⟨E x b,E (step x k) b,E (step (step x i) k) b,E (step x b) k,E (step (step x i) b) k⟩

theorem allowed {r:Graph}{k i j:Axis}{x:Nat}(hx:x∈V)(ik:i≠k)
    (odd:oddShores r k)(h:Data (on r) k i j x)(b:Axis)(hb:b∈rest k i j):
    Arm75.allowed (on r (step x k) i) (arm (on r) k i x b):=by
  obtain ⟨bk,bi,bj⟩:=remaining hb
  constructor
  · exact h.disagree b bk
  intro u v
  change on r (step x b) k=true at u
  change on r (step (step x i) b) k=true at v
  have l:=odd x (List.mem_range.mp hx) i b (Ne.symm bi) ik bk
  have c:=h.arms b bk bi bj
  have t:∀ a b d:Bool,even (false,d,a,b)=false → a≠b → d=false:=by decide +kernel
  simp only [shape,h.no] at l
  have m:on r (step x b) i=false:=t _ _ _ l c
  have p:=h.nonempty b bk bi bj
  simp only [shape,u,commute x b i,v,m] at p
  have z:∀ a:Bool,twin (true,true,false,a)=0 → a=true:=by decide +kernel
  have q:on r (step (step x b) k) i=true:=z _ p
  have w:=odd _ (List.mem_range.mp (small x k hx)) i b (Ne.symm bi) ik bk
  simp only [shape,commute x k b,commute x k i,q] at w
  have e:∀ a b c:Bool,even (c,true,a,b)=false → xor (xor a b) c=false:=by decide +kernel
  exact e _ _ _ w

theorem terminal (E:Lab)(st:steady E)(k i j:Axis)(x:Nat)
    (ik:i≠k)(jk:j≠k)(ij:i≠j)(h:Data E k i j x)
    (oddUp:even (shape E i j (step x k))=false)
    (allow:∀ b∈rest k i j,Arm75.allowed (E (step x k) i) (arm E k i x b)):False:=by
  let y:=step x i
  let X:=step x k
  let Y:=step y k
  let F:=fold E k
  let bit:=E X i
  have up(x:Nat)(b:Axis):E (step (step x k) b) k=E (step x b) k:=upperJoin E st k b x
  have v:∀ a b c d:Bool, solid (a,b,c,d)=1 → a=true∧b=true∧d=true:=by decide +kernel
  have f:=h.full
  simp only [shape,commute x j i] at f
  obtain ⟨tx,ty,top⟩:=v _ _ _ _ f
  have tj:E X j=false:=by
    have m:=h.disagree j jk tx
    rw [h.lx] at m
    change true≠E X j at m
    cases e:E X j <;>simp_all
  have uj:E Y j=bit:=by
    have b:∀ a b:Bool,even (a,true,false,b)=false → b=a:=by decide +kernel
    simp only [shape,commute x k j,commute x k i,top] at oddUp
    change even (bit,true,E X j,E Y j)=false at oddUp
    rw [tj] at oddUp
    exact b _ _ oddUp
  have ll:E y i=false:=(st x i).trans h.no
  have uu:E Y i=bit:=by unfold Y y bit X;rw [commute,st]
  have sx:E X k=true:=(st x k).trans h.ti
  have sy:E Y k=false:=(st y k).trans h.ui
  have t₁:E (step X i) k=false:=(up x i).trans h.ui
  have t₂:E (step X j) k=true:=(up x j).trans tx
  have s₁:E (step y i) k=true:=by rw [show step y i=x from twice x i];exact h.ti
  have s₂:E (step Y i) k=true:=(up y i).trans s₁
  have s₃:E (step Y j) k=true:=(up y j).trans ty
  have uy:E y k=false:=h.ui
  have ly:E y j=true:=h.ly
  have lyj:E (step y j) k=true:=ty
  have xx:E X i=bit:=rfl
  let count (L:Lab)(t:Nat):=total (rest k i j) (fun b=>(L t b).toNat)
  have tally (L:Lab)(t:Nat):count L t+(L t k).toNat+(L t i).toNat+(L t j).toNat=atV L t:=
    remove3 k i j ik jk ij (fun b=>(L t b).toNat)
  have ft (t:Nat):F t k=E t k:=by simp [F,fold]
  have fa (t:Nat)(b:Axis)(bk:b≠k):F t b=xor (E t b)
        (if E t k then E (step t b) k else !(E (step t b) k)):=foldArm E k b t bk
  have px:=tally E X
  have py:=tally E Y
  have qx:=tally F X
  have qy:=tally F Y
  have z:=tally E y
  have fx:=tally F x
  have fy:=tally F y
  simp only [ft,fa _ i ik,fa _ j jk,sx,sy,xx,uu,tj,uj,uy,ll,ly,h.ti,h.ui,h.no,h.lx,
     tx,t₁,t₂,s₁,s₂,s₃,lyj,Bool.false_eq_true,↓reduceIte,Bool.not_true,Bool.xor_false,
     Bool.xor_true,Bool.not_false,Bool.toNat_true,Bool.toNat_false,Nat.add_zero] at px py qx qy z fx fy
  have ⟨e₁,e₂⟩:=balanced st h
  change atV E X=6 at e₁
  change atV F X=5 at e₂
  have b₁:5≤atV E Y:=h.uy
  have b₂:5≤atV F Y:=h.fuy
  have b₃:5≤atV F x:=h.fx
  have b₄:5≤atV F y:=h.fy
  have b₅:atV E y=4:=h.dy
  have cnt:5≤count E Y+2*bit.toNat ∧ 5≤count F Y+2*bit.toNat ∧
      4≤count F y ∧ 4≤count E X ∧ 4≤count F x ∧
      (if bit then count F X else count E y)+bit.toNat≤3:=by
    cases a:bit <;>simp only [a,Bool.toNat_true,Bool.toNat_false,Bool.false_eq_true,↓reduceIte] at px py qx qy z fx fy ⊢ <;>omega
  let l:=(rest k i j).map (arm E k i x)
  have len:l.length=5:=by
    have n:=remove3 k i j ik jk ij (fun _=>1)
    simp only [const,axLen] at n
    simp only [l,List.length_map];omega
  have al:∀ a∈l,Arm75.allowed bit a:=by
    intro a ha; obtain ⟨b,hb,rfl⟩:=List.mem_map.mp ha
    exact allow b hb
  have transCount (p:Arm75.Arm→Nat) (L:Lab) (v:Nat)
      (hp:∀ b∈rest k i j,p (arm E k i x b)=(L v b).toNat):
      Arm75.total l p=count L v:=by
    unfold Arm75.total l
    rw [List.map_map]
    exact totalCong _ _ _ hp
  have nat (b:Bool):Arm75.val b=b.toNat:=by cases b <;>rfl
  have comp(b:Axis)(hb:b∈rest k i j):(!E x b)=E y b:=by
    obtain ⟨a,c,d⟩:=remaining hb
    have n:E x b≠E y b:=h.arms b a c d
    have g:∀ a b:Bool,a≠b→(!a)=b:=by decide +kernel
    exact g _ _ n
  have rule(b:Axis)(hb:b∈rest k i j):
      F x b=xor (E x b) (E (step x b) k) ∧
      F y b=xor (!E x b) (!E (step y b) k) ∧
      F X b=xor (E X b) (E (step x b) k) ∧
      F Y b=xor (E Y b) (!E (step y b) k):=by
    have t:E (step X b) k=E (step x b) k:=up x b
    have u:E (step Y b) k=E (step y b) k:=up y b
    simp [fa _ b (remaining hb).1,t,u,sx,sy,h.ti,uy,comp b hb]
  have c₁:=transCount Arm75.upperOdd E Y (fun b _=>nat (E Y b))
  have c₂:=transCount Arm75.upperT E X (fun b _=>nat (E X b))
  have c₃:=transCount Arm75.lowerFoldT F x (by
    intro b hb;rw [(rule b hb).1];exact nat _)
  have c₄:=transCount Arm75.lowerFoldU F y (by
    intro b hb;rw [(rule b hb).2.1];exact nat _)
  have c₅:=transCount Arm75.upperFoldU F Y (by
    intro b hb;rw [(rule b hb).2.2.2];exact nat _)
  have c₆:Arm75.total l (Arm75.negative bit)=(if bit then count F X else count E y):=by
    cases bit
    · apply transCount
      intro b hb;rw [←comp b hb];exact nat _
    · apply transCount
      intro b hb;rw [(rule b hb).2.2.1];exact nat _
  apply Arm75.impossible_of_counts bit l len al <;>
    simp only [nat,c₁,c₂,c₃,c₄,c₅,c₆] <;>omega

theorem impossible (r:Graph)(k i j:Axis)(x:Nat)(hx:x∈V)(ik:i≠k)(jk:j≠k)(ij:i≠j)
    (odd:oddShores r k)(h:Data (on r) k i j x):False:=by
  exact terminal _ (same r) k i j x ik jk ij h
    (odd _ (List.mem_range.mp (small x k hx)) i j ij ik jk)
    (allowed hx ik odd h)
#print axioms impossible
end Terminal176

