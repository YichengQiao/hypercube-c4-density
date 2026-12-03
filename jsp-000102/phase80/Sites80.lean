import Savings80
namespace Sites80
open Core75 Fold75 Bound75 Repair75 Shared78 Columns79 Inside79 Project80 Savings80
set_option maxHeartbeats 850000
set_option maxRecDepth 4200
def confined (g H:Graph)(i j k:Axis):=∀a:Axis,a≠i→a≠j→a≠k→colCost g H a=0
theorem confinedMax (g H:Graph)(i j k:Axis)(ct:confined g H i j k)(n:Nat)(b:Axis):
    total (plane b) (fun a=>min (colCost g H a) n)≤3*n:=by
  let u:=fun d a:Axis=>if a=d then n else 0
  have t(d:Axis):total axes (u d)=n:=by unfold u;rw [pick _ Sites75.nodup,if_pos (Sites75.member d)]
  have e(a:Axis):min (colCost g H a) n≤u i a+u j a+u k a:=by
    by_cases v:a=i
    · unfold u;rw [if_pos v];omega
    by_cases x:a=j
    · unfold u;rw [if_pos x];omega
    by_cases y:a=k
    · unfold u;rw [if_pos y];omega
    rw [ct _ v x y];omega
  let M:=fun a:Axis=>min (colCost g H a) n
  have a:=totalLe axes M _ (fun a _=>e a)
  rw [add,add,t,t,t]at a
  have z:=separate M b
  change total (plane b) M≤3*n
  omega
def short (n e a:Nat):=(n=4∧e=4∧a=12) ∨
  (n=5∧e=4∧a=15) ∨ (n=5∧e=5∧(a=14∨a=15))
def two (n e a:Nat):=(n=4∧e=3∧a=12) ∨ (n=4∧e=4∧a=11) ∨ (n=6∧e=7∧a=15)
def one (n e a:Nat):=(n=3∧e=2∧a=9) ∨ (n=5 ∧ 3≤e ∧ e≤5 ∧ a+e=18)
theorem classify (d n e a:Nat)(h:d≤14)(z:n≤6)(cap:e≤Gauge78.E n)
    (ed:a≤15)(sub:a≤3*n)(rate:d+2*a+2*e=15+7*n):
    (d≤12∧short n e a) ∨ (d=13∧two n e a) ∨ (d=14∧one n e a):=by
  have v:n=0∨n=1∨n=2∨n=3∨n=4∨n=5∨n=6:=by omega
  unfold short one two
  rcases v with t|t|t|t|t|t|t <;>subst n <;>simp [Gauge78.E] at cap <;>omega
def features (g H:Graph)(a:Axis)(P:Nat→Nat→Nat→Prop)(f:Mark):=
  P (volume f) (links a f) (hits g H a f)
theorem physical (g H r:Graph)(i j k b:Axis)(u:b≠i)(v:b≠j)(w:b≠k)
    (ct:confined g H i j k)(o:allOdd H)(eq:distance g H=15)(low:Empty79.low g)
    (ok:oddShores r b)(keep:agrees g r b)(limit:distance g r≤14):
    ∃f,Price g H r b f ∧
    ((distance g r≤12 ∧ features g H b short f) ∨
     (distance g r=13 ∧ features g H b two f) ∨
     (distance g r=14 ∧ features g H b one f)):=by
  have z:=ct b u v w
  obtain ⟨f,x⟩:=Savings80.price g H r b o (by rw [eq];exact low) ok keep (by omega)
  have n:=confinedMax g H i j k ct (volume f) b
  have s:=x.slots;have h:=x.harm;have e:=x.rate
  exact ⟨f,x,classify (distance g r) (volume f) (links b f) (hits g H b f)
    limit x.small x.cap (by omega) (by omega) (by omega)⟩
#print axioms physical
end Sites80
