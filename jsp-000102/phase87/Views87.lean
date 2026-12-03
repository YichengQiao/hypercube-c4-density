import Swap87
namespace Views87
open Core75 Groups86 Facet86 Swap87
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000
def target (third:Bool):Fin 7→Nat:=fun i=>
  ([38,40,40,if third then 42 else 41,43,if third then 43 else 44,51]:List Nat)[i.val]!
def matched (third:Bool)(g:Graph):=size g=target third ∧ joins g=85
def view (turn:Bool)(g:Graph):=if turn then swap g else g
theorem both (third turn:Bool)(g:Graph)(h:matched third g)(f:free g):
   matched third (view turn g) ∧ free (view turn g):=by
  cases turn
  · exact ⟨h,f⟩
  change matched third (swap g) ∧ free (swap g)
  refine ⟨⟨?_,(joinCount g).trans h.2⟩,freeSwap g f⟩
  funext d
  rw [Swap87.count,h.1]
  have t:∀b:Bool,∀i:Fin 7,target b (col i)=target b i:=by decide +kernel
  exact t third d
def number (turn:Bool)(d:Fin 7)(y:Fin 64):=
 if turn then 64*(col d).val+(slot d y).val else 64*d.val+y.val
theorem bits (turn:Bool)(g:Graph)(m:Nat)(h:codes g m)(d:Fin 7)(y:Fin 64):
  on (view turn g) (128+lower d y) (emb d)=m.testBit (number turn d y):=by
  cases turn
  · exact h _ _
  exact far _ _ h _ _
def sub (turn:Bool)(m base:Nat):=∀d:Fin 7,∀y:Fin 64,
  base.testBit (64*d.val+y.val)=true → m.testBit (number turn d y)=true
theorem project (third turn:Bool)(g:Graph)(m base:Nat)
    (n:matched third g)(f:free g)(h:codes g m)(s:sub turn m base):
    let r:=withFar (view turn g) base
    matched third r ∧ free r:=by
  obtain ⟨a,b⟩:=both third turn g n f
  dsimp only
  have inc (x:Nat)(hx:x<256)(d:Axis)(u:on (withFar (view turn g) base) x d=true):
      on (view turn g) x d=true:=by
    by_cases t:(addr x d)/8≥128 ∧ (addr x d)%8≠7
    · let i:=toDir d
      let y:=toSlot (addr x d)
      have z:addr x d=addr (128+lower i y) (emb i):=reverse ⟨x,hx⟩ d t
      unfold on at u ⊢
      rw [z]at u ⊢
      exact (bits turn g _ h _ _).trans (s i y ((physical _ _ i y).symm.trans u))
    unfold on withFar at u
    dsimp only at u
    rw [if_neg t]at u
    exact u
  refine ⟨⟨?_,?_⟩,?_⟩
  · rw [←a.1]
    funext d
    apply totalCong
    intro y _
    rw [keep _ _ _ (column d y).1]
  · rw [←a.2]
    apply totalCong
    intro x hx
    rw [keep _ _ _ (List.mem_range.mp hx)]
  intro x hx i j ne u
  exact b x hx i j ne ⟨inc x hx i u.1,inc x hx j u.2.1,
    inc _ (geometry ⟨x,hx⟩ i).2.1 j u.2.2.1,inc _ (geometry ⟨x,hx⟩ j).2.1 i u.2.2.2⟩

def survives (third:Bool)(m:Nat):=∃g,matched third g ∧ free g ∧ codes g m
theorem prune (third:Bool)(m:Nat)(choose:Graph→Bool)
    (root:Graph→Nat)(quota:Graph→Graph→Prop)
    (need:∀g,matched third g→free g→codes g m→
      sub (choose g) m (root g) ∧ quota g (withFar (view (choose g) g) (root g)))
    (test:∀g r,quota g r→matched third r→¬free r):¬survives third m:=by
  intro ⟨g,n,f,h⟩
  obtain ⟨s,q⟩:=need g n f h
  obtain ⟨a,b⟩:=project third _ _ _ _ n f h s
  exact test _ _ q a b

theorem residual (third:Bool)(g:Graph)(n:matched third g)(f:free g)
    (masks:List Nat)(closed:Nat→Prop)
    (atlas:matched third g→free g→∃h,Nonempty (Move g h) ∧ matched third h ∧
       ∃m∈masks,codes h m)
    (tests:∀m∈masks,closed m→¬survives third m):
    ∃m∈masks,survives third m ∧ ¬closed m:=by
  obtain ⟨h,⟨s⟩,q,m,hm,u⟩:=atlas n f
  have w:survives third m:=⟨h,q,moveFree _ _ s f,u⟩
  exact ⟨m,hm,w,fun t=>tests m hm t w⟩
#print axioms both
#print axioms bits
#print axioms project
#print axioms prune
#print axioms residual
end Views87
