import Field76
namespace Sectors76
open Core75 Fold75 Degree75 Sites75 Bound75 Field76
set_option maxHeartbeats 800000
set_option maxRecDepth 6000

def wt (x:Nat):=total axes (fun i=>(x.testBit i.val).toNat)
def label (x:Nat):Bool:=decide (wt x%2=1)
def shore (k:Axis)(s:Bool):=V.filter (fun x=>x.testBit k.val==s)
def part (k:Axis)(s b:Bool):=(shore k s).filter (fun x=>label x==b)

theorem bit (x:Nat) (i:Axis):(step x i).testBit i.val= !(x.testBit i.val):=by
  simp [step,Nat.testBit_xor,Nat.testBit_two_pow]
theorem side (x:Nat) (i d:Axis) (ne:i≠d):(step x i).testBit d.val=x.testBit d.val:=by
  have e:i.val≠d.val:=fun z=>ne (Fin.ext z)
  simp [step,Nat.testBit_xor,Nat.testBit_two_pow,e]
theorem other (x:Nat)(i:Axis):label (step x i)=(!label x):=by
  let f:=fun x (a:Axis)=>(Nat.testBit x a.val).toNat
  have g(y:Nat):skip (f y) i+f y i=wt y:=off _ _
  have t:=g x;have v:=g (step x i)
  have h:skip (f (step x i)) i=skip (f x) i:=by
    apply totalCong;intro a _
    by_cases c:a=i
    · simp [c]
    simp [c,f,side x i a (Ne.symm c)]
  rw [h] at v
  have n:f x i+f (step x i) i=1:=by unfold f;rw [bit];cases x.testBit i.val <;>rfl
  unfold label
  by_cases p:wt x%2=1
  · have e:wt (step x i)%2≠1:=by omega
    simp [p,e]
  · have e:wt (step x i)%2=1:=by omega
    simp [p,e]

theorem split (l:List Nat)(p:Nat→Bool)(b:Bool)(f:Nat→Nat):
    total (l.filter (fun x=>p x==b)) f+total (l.filter (fun x=>p x==(!b))) f=total l f:=by
  rw [filtered,filtered,←add];apply totalCong;intro x _;dsimp only
  cases p x <;>cases b <;>simp
theorem splitShore (k:Axis)(s:Bool)(f:Nat→Nat):
    total (shore k s) f+total (shore k (!s)) f=total V f:=split _ _ _ _
theorem splitPart (k:Axis)(s b:Bool)(f:Nat→Nat):
    total (part k s b) f+total (part k s (!b)) f=total (shore k s) f:=split _ _ _ _
theorem partV {k:Axis}{s b:Bool}{x:Nat}(h:x∈part k s b):x∈V:=
  (List.mem_filter.mp (List.mem_filter.mp h).1).1

theorem exchange (k:Axis)(s:Bool)(f:Nat→Nat):
    total (shore k s) (fun x=>f (step x k))=total (shore k (!s)) f:=by
  unfold shore;rw [filtered,filtered,←repeatSum (fun x=>if x.testBit k.val==(!s) then f x else 0) k]
  apply totalCong;intro x _;simp only [bit]
  cases s <;>cases x.testBit k.val <;>rfl
theorem turn (k a:Axis)(s b:Bool)(ak:a≠k)(f:Nat→Nat):
    total (part k s b) (fun x=>f (step x a))=total (part k s (!b)) f:=by
  unfold part shore;rw [filtered,filtered,filtered,filtered,
    ←repeatSum (fun x=>if x.testBit k.val==s then (if label x==(!b) then f x else 0) else 0) a]
  apply totalCong;intro x _;simp only [side x a k ak,other]
  cases b <;>cases label x <;>rfl

theorem length (k:Axis)(s b:Bool):(part k s b).length=64:=by
  have h:=splitShore k s (fun _=>1)
  have t:=exchange k s (fun _=>1)
  have q:=splitPart k s b (fun _=>1)
  have ex:∀k:Axis,∃a:Axis,a≠k:=by
    intro i;by_cases q:i=0
    · subst i;exact ⟨1,by decide⟩
    · exact ⟨0,Ne.symm q⟩
  obtain ⟨a,ak⟩:=ex k
  have m:=turn k a s b ak (fun _=>1)
  simp only [const,vLen] at h t q m
  omega

def matchN (E:Lab)(k:Axis)(x:Nat):=total (H k) (fun a=>equal (E x k) (E x a))
def squares (E:Lab)(k:Axis)(x:Nat):=degH E k x*degH E k x+lack E k x*lack E k x
theorem tally (E:Lab)(k:Axis)(x:Nat):
    4*charge (atV E x)+6*atV E x+3=squares E k x+2*matchN E k x:=by
  have h:=HV E k x
  have n:=missing E k x
  have c:matchN E k x=if E x k then degH E k x else lack E k x:=by
    cases q:E x k <;>simp [matchN,q,degH,lack,equal]
  have iden:∀ (t:Fin 8)(b:Bool),let d:=t.val+b.toNat
      4*charge d+6*d+3=t.val*t.val+(7-t.val)*(7-t.val)+2*(if b then t.val else 7-t.val):=by decide +kernel
  have u:=iden ⟨degH E k x,by omega⟩ (E x k)
  rw [c,←h];unfold squares
  rw [show lack E k x=7-degH E k x by omega]
  exact u

theorem transfer (k:Axis)(s b:Bool)(f:Nat→Axis→Nat):
    total (part k s b) (fun x=>total (H k) (fun i=>f (step x i) i))=
    total (part k s (!b)) (fun x=>total (H k) (f x)):=by
  rw [swapTotals (part k s b),swapTotals (part k s (!b))]
  apply totalCong;intro i hi
  exact turn k i s b (HM.mp hi) (fun x=>f x i)

theorem permDegree (E:Lab)(k:Axis)(s b:Bool)(st:steady E):
    total (part k s b) (degH E k)=total (part k s (!b)) (degH E k):=by
  have q:=transfer k s b (fun x i=>(E x i).toNat)
  unfold steady at st; simp only [st] at q
  exact q

def OddAll (E:Lab)(k:Axis):=∀x∈V,Odd E k x
theorem squareSum (E:Lab)(k:Axis)(s b:Bool)(st:steady E)(o:OddAll E k):
    total (part k s b) (squares E k)=1792:=by
  have point(x:Nat):total (H k) (fun a=>value E k (step x a) a)=squares E k x:=by
    have h(a:Axis):value E k (step x a) a=
        degH E k x*(E x a).toNat+lack E k x*(!E x a).toNat:=by
      simp only [value,st x a,twice]
      cases E x a <;>simp
    simp only [h,add,scale]
    rfl
  have q:=transfer k s b (value E k)
  have v:=totalCong (part k s (!b)) _ _ (fun x hx=>field E k x st (o x (partV hx)))
  rw [v,const,length] at q
  simp only [point] at q
  exact q

theorem matchSum (E:Lab)(k:Axis)(s b:Bool)(st:steady E):
    total (part k s b) (matchN E k)+
    total (part k s (!b)) (matchN (fold E k) k)=448:=by
  let F:=fold E k
  let c:=fun x a=>equal (F x k) (F x a)
  have z:=transfer k s b c
  change _=total (part k s (!b)) (matchN F k) at z
  change _+total (part k s (!b)) (matchN F k)=448
  rw [←z,←add]
  have w(x:Nat):matchN E k x+total (H k) (fun i=>c (step x i) i)=7:=by
    unfold matchN
    rw [←add]
    have p(a:Axis)(ha:a∈H k):equal (E x k) (E x a)+c (step x a) a=1:=by
      have h:=stay E st k x a
      change F (step x a) a=F x a at h
      unfold c;rw [h]
      simp only [F,fold,if_neg (HM.mp ha),↓reduceIte]
      cases E x k <;>cases E x a <;>cases E (step x a) k <;>rfl
    rw [totalCong _ _ _ p,const,HL]
  simp only [w,const,length]

def sectorQ (E:Lab)(k:Axis)(s b:Bool):=total (part k s b) (fun x=>charge (atV E x))
def shoreQ (E:Lab)(k:Axis)(s:Bool):=total (shore k s) (fun x=>charge (atV E x))
def horiz (E:Lab)(k:Axis)(s:Bool):=total (part k s false) (degH E k)
def joins (E:Lab)(k:Axis)(s:Bool):=total (shore k s) (fun x=>(E x k).toNat)
theorem size (E:Lab)(k:Axis)(s b:Bool)(st:steady E):
    total (part k s b) (degH E k)=horiz E k s:=by
  cases b
  · rfl
  · exact permDegree E k s true st

theorem degreeSum (E:Lab)(k:Axis)(s b:Bool)(st:steady E):
    total (part k s b) (atV E)+total (part k s (!b)) (atV (fold E k))=
     horiz E k s+horiz (fold E k) k s+joins E k s:=by
  have h(F:Lab)(j:Bool)(t:steady F):total (part k s j) (atV F)=
     horiz F k s+total (part k s j) (fun x=>(F x k).toNat):=by
    have p:=totalCong (part k s j) _ _ (fun x _=>HV F k x)
    rw [add,size _ _ _ _ t] at p
    exact p.symm
  rw [h E b st,h (fold E k) (!b) (stay E st k)]
  have f(x:Nat):fold E k x k=E x k:=by simp [fold]
  simp only [f,joins]
  rw [←splitPart k s b]
  omega

theorem chargeSum (E:Lab)(k:Axis)(s b:Bool)(st:steady E)(o:OddAll E k):
    4*sectorQ E k s b+6*total (part k s b) (atV E)+192=
      1792+2*total (part k s b) (matchN E k):=by
  have p:=totalCong (part k s b) _ _ (fun x _=>tally E k x)
  simp only [add,scale,const,length,squareSum _ _ _ _ st o] at p
  exact p

theorem identity (r:Graph)(k:Axis)(o:oddShores r k)(s b:Bool):
    let E:=on r
    let F:=fold E k
    2*(sectorQ E k s b+sectorQ F k s (!b))+3*(horiz E k s+horiz F k s+joins E k s)=2048:=by
  have od:OddAll (on r) k:=by
    intro x hx a ha b hb ne;exact o x (List.mem_range.mp hx) a b ne (HM.mp ha) (HM.mp hb)
  have fd:OddAll (fold (on r) k) k:=by
    intro x hx a ha b hb ne
    exact (parity (on r) k a b (HM.mp ha) (HM.mp hb) x).trans (od x hx a ha b hb ne)
  have a:=chargeSum (on r) k s b (same r) od
  have c:=chargeSum (fold (on r) k) k s (!b) (stay _ (same r) k) fd
  have n:=matchSum (on r) k s b (same r)
  have d:=degreeSum (on r) k s b (same r)
  dsimp only;omega

theorem bounds (r:Graph)(k:Axis)(o:oddShores r k)(s b:Bool):
    let E:=on r
    let F:=fold E k
    let w:=sectorQ E k s b+sectorQ F k s (!b)
    let q:=shoreQ E k s+shoreQ F k s
    w%3=1 ∧ 1≤w ∧ 2*w=q ∧ q%6=2 ∧ 2≤q:=by
  have a:=identity r k o s b
  have c:=identity r k o s (!b)
  dsimp only at a c ⊢
  rw [Bool.not_not] at c
  have both(E:Lab):sectorQ E k s b+sectorQ E k s (!b)=shoreQ E k s:=
    splitPart _ _ _ _
  have t:=both (on r);have u:=both (fold (on r) k)
  omega

theorem entire (r:Graph)(k:Axis)(o:oddShores r k):
    let n:=Q (on r)+Q (fold (on r) k)
    n%6=4 ∧ 4≤n:=by
  have a:=bounds r k o true true
  have b:=bounds r k o false true
  have both(E:Lab):shoreQ E k true+shoreQ E k false=Q E:=splitShore _ true _
  have t:=both (on r);have u:=both (fold (on r) k)
  dsimp only at a b ⊢
  omega
#print axioms identity
#print axioms bounds
#print axioms entire
end Sectors76

