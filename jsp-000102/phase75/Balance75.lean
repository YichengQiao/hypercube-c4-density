import Degree75
namespace Balance75
open Core75 Fold75 Degree75
set_option maxHeartbeats 3500000
set_option maxRecDepth 8100

abbrev Tile:=Axis→Axis→Nat
def hor (k : Axis) (f : Tile) : Tile:= fun a b =>
  if a=k ∨ b=k ∨ a=b then 0 else f a b
def ver (k : Axis) (f : Axis→Nat) : Tile:=fun a b=>
  (if a=k then (if b=k then 0 else f b) else 0)+
  (if b=k then (if a=k then 0 else f a) else 0)
def horFaces (E : Lab) (k : Axis) (f : Shape→Nat):=
  box (hor k (fun a b=>census E a b f))
def verFaces (E : Lab) (k : Axis) (f : Shape→Nat):=
  box (ver k (fun b=>census E k b f))

theorem plus (f g : Tile) : box (fun a b=>f a b+g a b)=box f+box g:=by
  simp only [box,add]
theorem times (j : Nat) (f : Tile) : box (fun a b=>j*f a b)=j*box f:=by
  simp only [box,scale]
theorem sym (E : Lab) (a b : Axis): eqs E a b=eqs E b a:=by
  unfold eqs
  apply totalCong;intro x _
  cases E x a <;> cases E x b <;> rfl
theorem diag (E : Lab) (a : Axis):eqs E a a=256:=by simp [eqs,equal,const,vLen]

theorem verCount (f : Axis→Nat) (k : Axis):
    box (ver k f)+2*f k=2*total axes f:=by
  have h:∀ k:Axis,k∈axes:=by decide +kernel
  have n:axes.Nodup:=by decide +kernel
  let q:=fun i=>if i=k then 0 else f i
  have p:total axes q+f k=total axes f:=by
    have v:=pick axes n k f
    rw [if_pos (h k)] at v
    rw [←v,←add]
    apply totalCong;intro x _;by_cases b:x=k <;>simp [q,b]
  have v (a:Axis):total axes (fun b=> if b=k then q a else 0)=q a:=by
    rw [pick axes n k,if_pos (h k)]
  unfold ver box
  change total axes (fun a=>total axes fun b=>(if a=k then q b else 0)+(if b=k then q a else 0))+2*f k=_
  simp only [add]
  rw [swapTotals axes axes (fun a b=>if a=k then q b else 0)]
  simp only [v]
  change total axes q+total axes q+2*f k=_
  omega

def base (a b : Axis):=if a=b then 4096 else 2048
def hf (E : Lab) (k : Axis) (u : Shape→Nat):=hor k (fun a b=>census E a b u)
def vf (E : Lab) (k : Axis) (u : Shape→Nat):=ver k (fun b=>census E k b u)

theorem tile (E : Lab) (s : steady E) (k a b : Axis):
    let D:=fold E k
    14*eqs E a b+2*eqs D a b+7*hf E k dn a b+hf D k dn a b+12*vf E k twin a b+6*ver k (dir E) a b=
    base a b+7*hf E k up a b+hf D k up a b+12*vf E k solid a b+6*ver k (dir D) a b:=by
  dsimp only
  by_cases ab:a=b
  · subst b
    by_cases e:a=k <;>simp [diag,hf,vf,hor,ver,base,e]
  by_cases ak:a=k
  · subst a
    have t:=normal E s k b (Ne.symm ab)
    simp [hf,vf,ver,hor,base,ab,Ne.symm ab]
    omega
  by_cases bk:b=k
  · subst b
    have t:=normal E s k a ak
    rw [sym E a k,sym (fold E k) a k]
    simp [hf,vf,ver,hor,base,ak]
    omega
  have t:=score E s a b
  have z:=score (fold E k) (stay E s k) a b
  simp [hf,vf,hor,ver,base,ak,bk,ab]
  omega

theorem raw (E : Lab) (s : steady E) (k : Axis):
    let D:=fold E k
    96*totD E+56*Q E+8*Q D+7*horFaces E k dn+horFaces D k dn+12*verFaces E k twin=
    131072+7*horFaces E k up+horFaces D k up+12*verFaces E k solid:=by
  let D:=fold E k
  have cong (f g : Tile) (ok:∀ a b,f a b=g a b):box f=box g:=
    congrArg box (funext fun a=>funext (ok a))
  have e:=cong _ _ (tile E s k)
  simp only [plus,times] at e
  change 14*gross E+2*gross D+7*horFaces E k dn+horFaces D k dn+
     12*verFaces E k twin+6*box (ver k (dir E))=
     box base+7*horFaces E k up+horFaces D k up+12*verFaces E k solid+6*box (ver k (dir D)) at e
  have b:box base=147456:=by decide +kernel
  have v:=verCount (dir E) k
  have u:=verCount (dir D) k
  have x:dir E k=dir D k:=by simp [D,dir,fold]
  rw [measured,measured,b] at e
  change _+_=2*totD E at v
  change _+_=2*totD D at u
  dsimp only
  unfold D at *
  omega

theorem identity (g : Graph) (k : Axis) :
    let E:=on g
    let D:=fold E k
    192*edgeCount g+56*Q E+8*Q D+7*horFaces E k dn+horFaces D k dn+12*verFaces E k twin=
    131072+7*horFaces E k up+horFaces D k up+12*verFaces E k solid:=by
  have h:=raw (on g) (same g) k
  dsimp only at *
  rw [countG] at h
  omega
#print axioms identity
end Balance75
