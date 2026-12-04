import Least89
namespace Pivot90
open Core75 Fold75 Degree75 Shared78 Project80 PairBase78 Columns79 Budget81 Defect80 Parity81
set_option maxHeartbeats 1600000
def at13 (g H:Graph)(i:Axis):= allOdd H ∧ distance g H=15 ∧ value g i=13
def best (g H:Graph)(i:Axis):= ∀ j K,at13 g K j →
   colCost g H i≤colCost g K j ∧
   (colCost g H i=colCost g K j→Five87.low g H i≤Five87.low g K j)
private theorem pick (P:Graph→Axis→Prop)(f:Graph→Axis→Nat)(n:Nat)
    (h:∃K j,P K j ∧ f K j≤n):∃K j,P K j ∧ ∀H i,P H i→f K j≤f H i:=by
  induction n with
  | zero=>
    obtain ⟨K,j,k,b⟩:=h
    exact ⟨K,j,k,by intro H i _;omega⟩
  | succ n ih=>
    by_cases e:∃K j,P K j ∧ f K j≤n
    · exact ih e
    obtain ⟨K,j,k,b⟩:=h
    refine ⟨K,j,k,fun H i p=>?_⟩
    have l:¬ f H i≤n:=fun a=>e ⟨H,i,p,a⟩
    omega
theorem choose (g H:Graph)(i:Axis)(c:Cases85.Case g H i 15 13)(s:colCost g H i≤3):
    ∃j K,Cases85.Case g K j 15 13 ∧ colCost g K j≤3 ∧ best g K j:=by
  have h:at13 g H i:=⟨c.near.1.1,c.cost,c.count⟩
  obtain ⟨R,r,p,q⟩:=pick (at13 g) (colCost g) 3 ⟨H,i,h,s⟩
  let M:=fun K j=>at13 g K j ∧ colCost g K j=colCost g R r
  obtain ⟨K,j,⟨⟨o,t,v⟩,l⟩,u⟩:=pick M (Five87.low g) _ ⟨R,r,⟨p,rfl⟩,Nat.le_refl _⟩
  have b:best g K j:=fun a B w=>⟨by rw [l];exact q B a w,fun y=>u B a ⟨w,y.symm.trans l⟩⟩
  have n:Star81.preferred g K j:=⟨⟨o,by rw [t,←c.cost];exact c.near.1.2⟩,
    fun B a y=>(b j B ⟨a,y.trans t,v⟩).1⟩
  have m:Threshold81.least g j:=by intro a;rw [v,←c.count];exact c.leastV a
  have z:=Nat.le_trans (b i H h).1 s
  exact ⟨j,K,⟨c.good,c.size,c.defect,m,v,n,t,by omega,
    fun y=>by rw [←v,←t];exact Rows82.flat _ _ _ o y⟩,z,b⟩
theorem shores (g H:Graph)(i:Axis)(c:Cases85.Case g H i 15 13)(z:2≤colCost g H i):
    2≤Five87.low g H i ∧ Five87.low g H i≤6:=by
  have h(s:Bool):Copy81.fixed H i s:=fun x hx _ a b ne _ _=>c.near.1.1 x hx a b ne
  have l:=Shore81.strict g H H i true c.near (by omega) (h true)
  have r:=Shore81.strict g H H i false c.near (by omega) (h false)
  have s:=Shore81.split g H i
  have e:=c.cost
  have v:=c.count
  unfold Five87.low
  omega
theorem sites (n z t h o k:Nat)(small:n≤6)
    (tree:t+1≤z)(missing:h+2*o≤2*z)(balance:k+1+3*z=n+t+h):
    k+2≤n ∧ k≤4 ∧ o≤2 ∧ (o=2→n=6 ∧ t+1=z ∧ h+4=2*z ∧ k=0):=by omega
#print axioms choose
#print axioms shores
#print axioms sites
end Pivot90
