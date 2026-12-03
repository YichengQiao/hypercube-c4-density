import Roots88
namespace Atlas88
open Facet86 Swap87 Core75 Groups86 Views87 Masks86 Roots88
set_option maxRecDepth 24000
set_option maxHeartbeats 6000000
def rows (sixth:Bool):=if sixth then row6 else row4
def ids (sixth:Bool):=(rows sixth).flatMap fun g=>g.2.map Prod.fst
theorem four:(ids false).Perm (List.range 184):=by decide +kernel
theorem six:(ids true).Perm (List.range 281):=by decide +kernel
def valid (g:Group):=g.2.all (fun m=>(m.2 &&& g.1)==g.1)
theorem checked:∀b:Bool,(rows b).all valid=true:=by decide +kernel
theorem inclusion (b:Bool)(g:Group)(h:g∈rows b)(m:Nat×Nat)(u:m∈g.2):sub false m.2 g.1:=by
  have a:=List.all_eq_true.mp (checked b) g h
  have q:=eq_of_beq (List.all_eq_true.mp a m u)
  intro d y v
  have z:=congrArg (fun x:Nat=>x.testBit (64*d.val+y.val)) q
  simpa only [number,Bool.false_eq_true,↓reduceIte,Nat.testBit_and,v,Bool.and_true]using z
def counts (a b c d:Nat)(i:Fin 7):Nat:=([38,40,a,b,c,d,51]:List Nat)[i.val]!
def target₀ (sixth:Bool):=if sixth then counts 41 42 42 43 else counts 41 41 42 44
def profile (sixth:Bool)(g:Graph):=size g=target₀ sixth ∧ joins g=85
theorem transfer (b:Bool)(a0:Group)(p:a0∈rows b)(m0:Nat×Nat)(u0:m0∈a0.2)
  (g:Graph)(h:codes g m0.2)(a:profile b g)(ok:free g):
  profile b (withFar g a0.1) ∧ free (withFar g a0.1):=by
  let base:=a0.1
  have s:=inclusion b a0 p m0 u0
  change profile b (withFar g base) ∧ free (withFar g base)
  have inc (x:Nat)(hx:x<256)(d:Axis)(u:on (withFar g base) x d=true):
      on g x d=true:=by
    by_cases t:(addr x d)/8≥128 ∧ (addr x d)%8≠7
    · let i:=toDir d
      let y:=toSlot (addr x d)
      have z:addr x d=addr (128+lower i y) (emb i):=reverse ⟨x,hx⟩ d t
      unfold on at u ⊢
      rw [z]at u ⊢
      exact (h i y).trans (s i y ((physical _ _ i y).symm.trans u))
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
  exact ok x hx i j ne ⟨inc x hx i u.1,inc x hx j u.2.1,
    inc _ (geometry ⟨x,hx⟩ i).2.1 j u.2.2.1,inc _ (geometry ⟨x,hx⟩ j).2.1 i u.2.2.2⟩

def atlas (b:Bool)(G:Graph):=∃H,Nonempty (Facet86.Move G H) ∧ profile b H ∧
   ∃g∈rows b,∃m∈g.2,codes H m.2
def tests (b:Bool):=∀g∈rows b,∀m∈g.2,∀G:Graph,profile b G→codes G m.2→
    (profile b (withFar G g.1) ∧ free (withFar G g.1))→¬free G
theorem forbidden (b:Bool)(G:Graph)(f:free G)(cover:profile b G→atlas b G)
  (verified:tests b):¬profile b G:=by
  intro a
  obtain ⟨H,⟨w⟩,n,g,h,m,u,q⟩:=cover a
  have c:=Facet86.moveFree G H w f
  exact verified g h m u H n q (transfer b g h m u H q n c) c
#print axioms four
#print axioms six
#print axioms checked
#print axioms transfer
#print axioms forbidden
end Atlas88
