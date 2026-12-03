import Four88
import NoSpoke88
namespace Upper88
open Ring88 Core75 Budget88 Four88
def changes (g h:Graph):Graph:=fun e=>g e && !h e
theorem balance (g h:Graph):
    edgeCount g+edgeCount (changes h g)=edgeCount h+edgeCount (changes g h):=by
  have a(i:Axis)(x:Nat):(on g x i).toNat+(on (changes h g) x i).toNat=
     (on h x i).toNat+(on (changes g h) x i).toNat:=by
    unfold on changes;cases g (addr x i) <;> cases h (addr x i) <;> decide
  unfold edgeCount
  rw [←add,←add]
  apply totalCong
  intro i _
  rw [←add,←add]
  exact totalCong _ _ _ (fun x _=>a i x)
def lateral (m:Board)(es:List Nat):=∀t q:K,exterior t q∈es→
   4≤price m (exterior t q)
theorem one (m:Board)(b:Bool)(p:bounded m b)(es:List Nat)(h:es.Nodup)
    (k:∀e∈es,eligible m b e)(c:lateral m es):es.length≤1:=by
  have lo(e:Nat)(w:e∈es):4≤price m e:=by
    obtain ⟨r,_,y⟩:=List.any_eq_true.mp (reach _ _ _ p (k e w)).1
    obtain ⟨s,_,z⟩:=List.any_eq_true.mp y
    have a:=eq_of_beq z
    rw [←a]at w ⊢
    exact c _ _ w
  have t:=totalLe es _ _ lo
  rw [Core75.const]at t
  have u:=usage m b p es h k
  omega
theorem sharp (g h:Graph)(e:edgeCount h=682)(r:edgeCount (changes h g)≤7)
    (m:Board)(inside outside degree:J→Nat)(missing spare:Nat)
    (needDeg:40≤total rows degree+missing)(limit:missing≤2)
    (arms:∀j,degree j=2+inside j+outside j)
    (inner:total rows inside≤12)(inc:∀j,outside j≤3+used m j)
    (avail:1+total rows (used m)+spare≤edgeCount (changes h g))
    (small:spare=0→∀j,inside j≤3)
    (extra:spare=0→missing=2→∃b, (∀j,8+stock b j≤degree j) ∧
       ∃es:List Nat,es.Nodup ∧ edgeCount (changes g h)≤4+es.length ∧
         lateral m es ∧ ∀u∈es,eligible m b u):
    edgeCount (changes h g)=7 ∧ edgeCount (changes g h)≤5 ∧ edgeCount g≤680:=by
  obtain ⟨a,z,d,_⟩:=radial m inside outside degree missing spare needDeg limit arms inner inc (by omega)
  obtain ⟨b,lo,es,p,t,x,w⟩:=extra z d
  have u:=support m inside outside degree b a arms (small z) inc lo
  have k:=one m b u es p w x
  have q:=balance g h
  omega
#print axioms balance
#print axioms one
#print axioms sharp
end Upper88
