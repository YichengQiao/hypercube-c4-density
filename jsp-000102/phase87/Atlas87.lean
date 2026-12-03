import Roots87
namespace Atlas87
open Core75 Groups86 Views87 Masks86 Roots87
set_option maxRecDepth 24000
set_option maxHeartbeats 6000000
def rows (third:Bool):=if third then row3 else row1
def ids (third:Bool):=(rows third).flatMap fun g=>g.2.map Prod.fst
theorem cover₁:(ids false).Perm (List.range 128):=by decide +kernel
theorem cover₃:(ids true).Perm (List.range 99):=by decide +kernel
def valid (g:Group):=g.2.all (fun m=>(m.2 &&& g.1)==g.1)
theorem checked:∀b:Bool,(rows b).all valid=true:=by decide +kernel
theorem inclusion (b:Bool)(g:Group)(h:g∈rows b)(m:Nat×Nat)(u:m∈g.2):sub false m.2 g.1:=by
  have a:=List.all_eq_true.mp (checked b) g h
  have q:=eq_of_beq (List.all_eq_true.mp a m u)
  intro d y v
  have z:=congrArg (fun x:Nat=>x.testBit (64*d.val+y.val)) q
  simpa only [number,Bool.false_eq_true,↓reduceIte,Nat.testBit_and,v,Bool.and_true]using z
def read (turn:Bool)(G:Graph)(base:Nat):=view turn (withFar G base)
theorem bothWays (b:Bool)(g:Group)(h:g∈rows b)(m:Nat×Nat)(u:m∈g.2)
  (G:Graph)(q:codes G m.2)(n:matched b G)(f:free G)(turn:Bool):
  matched b (read turn G g.1) ∧ free (read turn G g.1):=by
  obtain ⟨a,c⟩:=Views87.project b false G _ _ n f q (inclusion b g h m u)
  exact both b turn _ a c
def atlas (b:Bool)(G:Graph):=∃H,Nonempty (Facet86.Move G H) ∧ matched b H ∧
   ∃g∈rows b,∃m∈g.2,codes H m.2
def tests (b:Bool):=∀g∈rows b,∀m∈g.2,∀G:Graph,matched b G→codes G m.2→
    (∀t,matched b (read t G g.1) ∧ free (read t G g.1))→¬free G
theorem forbidden (b:Bool)(G:Graph)(f:free G)(cover:matched b G→atlas b G)
  (verified:tests b):¬matched b G:=by
  intro a
  obtain ⟨H,⟨w⟩,n,g,h,m,u,q⟩:=cover a
  have c:=Facet86.moveFree G H w f
  exact verified g h m u H n q (bothWays b g h m u H q n c) c
#print axioms cover₁
#print axioms cover₃
#print axioms checked
#print axioms bothWays
#print axioms forbidden
end Atlas87
