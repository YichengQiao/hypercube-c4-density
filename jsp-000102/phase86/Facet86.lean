import Groups86
namespace Facet86
open Core75 Masks86 Groups86
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

def size (g:Graph)(d:Fin 7):=total (List.finRange 64)
    fun y=>(on g (lower d y) (emb d)).toNat
def joins (g:Graph):=total (List.range 128) fun x=>(on g x (7:Axis)).toNat
def near (g:Graph):=(List.finRange 7).map (size g)=[38,40,41,41,43,43,51] ∧ joins g=85

theorem keep (G:Graph)(w:Nat)(x:Nat)(p:x<128)(d:Axis):
    on (withFar G w) x d=on G x d:=by
  have x0:=Nat.min_le_left x (step x d)
  have e:addr x d/8<128:=by unfold addr; omega
  unfold on withFar;dsimp only
  rw [if_neg (by omega)]

theorem preserve (G:Graph)(w:Nat):near (withFar G w)↔near G:=by
  have t:∀d:Fin 7,∀y:Fin 64,lower d y<128:=by decide +kernel
  have a:size (withFar G w)=size G:=by
    funext d
    apply totalCong
    intro x _
    rw [keep _ _ _ (t _ _) _]
  have b:joins (withFar G w)=joins G:=by
    apply totalCong
    intro x hx
    rw [keep _ _ _ (List.mem_range.mp hx) _]
  unfold near;rw [a,b]

def recognized (G:Graph)(g:Group):=∃m∈g.2,codes G m.2
def direct (g:Group):=∀G,near G→recognized G g→¬free G
def reduced (g:Group)(quota:Nat→Graph→Prop):=
  ∀G,near G→(∃m∈g.2,quota m.1 G)→near (withFar G g.1) → ¬free (withFar G g.1)
theorem coveredGroup (g:Group)(h:g∈groups)(quota:Nat→Graph→Prop)
    (necessary:∀m∈g.2,∀G,near G→codes G m.2→free G→quota m.1 G)
    (tested:reduced g quota):direct g:=by
  intro G n a f
  obtain ⟨m,hm,k⟩:=a
  exact tested G n ⟨m,hm,necessary m hm G n k f⟩ ((preserve _ _).mpr n) (actual G g h m hm k f)

theorem residual (G:Graph)(n:near G)(f:free G)(atlas:∃g∈groups,recognized G g)
    (done:Group→Prop)(h:∀g∈groups,done g→direct g):
    ∃g∈groups,recognized G g ∧ ¬done g:=by
  obtain ⟨g,hg,y⟩:=atlas
  exact ⟨g,hg,y,fun z=>h g hg z G n y f⟩
theorem excluded (G:Graph)(f:free G)(atlas:near G→∃g∈groups,recognized G g)
    (tests:∀g∈groups,direct g):¬near G:=by
  intro n
  obtain ⟨g,h,y⟩:=atlas n
  exact tests _ h G n y f
structure Move (g h:Graph) where
    point:Nat→Nat
    dim:Axis→Axis
    inj:∀a b,dim a=dim b→a=b
    inside:∀x<256,point x<256
    commutes:∀x<256,∀i:Axis,point (step x i)=step (point x) (dim i)
    edges:∀x<256,∀i:Axis,on h x i=on g (point x) (dim i)
    quotas:near g→near h
theorem moveFree (G H:Graph)(m:Move G H)(f:free G):free H:=by
  intro x hx a b n w
  have k:∀x:Fin 256,∀j:Axis,step x j<256:=by decide +kernel
  rw [m.edges x hx,m.edges x hx,m.edges _ (k ⟨x,hx⟩ a),m.edges _ (k ⟨x,hx⟩ b),
      m.commutes x hx,m.commutes x hx]at w
  exact f _ (m.inside x hx) _ _ (fun y=>n (m.inj a b y)) w
def reaches (G:Graph)(g:Group):=∃H, Nonempty (Move G H) ∧ recognized H g
theorem orbit (G:Graph)(n:near G)(f:free G)(atlas:∃g∈groups,reaches G g)
    (done:Group→Prop)(h:∀g∈groups,done g→direct g):
    ∃g∈groups,reaches G g ∧ ¬done g:=by
  obtain ⟨g,hg,t⟩:=atlas
  refine ⟨g,hg,t,?_⟩
  intro q
  obtain ⟨H,⟨m⟩,a⟩:=t
  exact h g hg q H (m.quotas n) a (moveFree G H m f)
theorem retry (g:Group)(h:g∈groups)(qo:Nat→Graph→Prop)
    (need:∀m∈g.2,∀G,near G→codes G m.2→free G→qo m.1 G)
    (test:∀G,near (withFar G g.1)→free (withFar G g.1)→∀m∈g.2,
                     qo m.1 G→¬free (withFar G m.2)):direct g:=by
  intro G n a f
  obtain ⟨m,hg,k⟩:=a
  apply test G ((preserve _ _).mpr n) (actual _ _ h _ hg k f) m hg (need m hg G n k f)
  intro x hx i j e u
  have t:∀x:Fin 256,∀d:Axis,step x d<256:=by decide +kernel
  rw [reconstruct _ _ k x hx,reconstruct _ _ k x hx,reconstruct _ _ k _ (t ⟨x,hx⟩ i),
      reconstruct _ _ k _ (t ⟨x,hx⟩ j)]at u
  exact f x hx i j e u
theorem forbidden (G:Graph)(f:free G)(atlas:near G→∃g∈groups,reaches G g)
    (tests:∀g∈groups,direct g):¬near G:=by
  intro n
  obtain ⟨_,_,_,w⟩:=orbit G n f (atlas n) (fun _=>True) (fun g h _=>tests g h)
  exact w True.intro
#print axioms forbidden
#print axioms retry
#print axioms moveFree
#print axioms orbit
#print axioms preserve
#print axioms coveredGroup
#print axioms residual
#print axioms excluded
end Facet86
