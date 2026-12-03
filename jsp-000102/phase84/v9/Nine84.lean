import Arms83
namespace Nine84
open Core75 Arms83

theorem bounds (z t:Nat)(n:Nat)(m bR k:Nat)
    (pos:z≥2)(small:n≥4)(order:n≤m)(amount:n+m+z=15)
    (rad:7*z≤n+m+9+2*t)
    (links:z≤3→t+1≤z)(four:z=4→t≤4)(five:z=5→t≤6)
    (six:z=6→t≤9)(seven:z=7→t≤12)
    (b:bR≤2*z)(u:k+3+3*z=n+t+bR):
    z≤4 ∧ n≤6 ∧ (z=4→t=4) ∧
    (z≤3→ k≤n-4 ∧
      (∀d:Nat,bR≤d+2*(z-1)→6≤d+n) ∧
      (bR≤2*(z-1)→n=6∧ t+1=z∧ bR=2*(z-1))) :=by
  have upper:z≤4:=by omega
  refine ⟨upper,by omega,by omega,?_⟩
  intro a
  have e:=links a
  exact ⟨by omega,by omega,by omega⟩

theorem pack (es:List Nat)(a b r:Nat→Bool)(z t:Nat)
    (pos:z≥2) (amount:size es a+size es b+z=15)
    (small:size es a≥4)(order:size es a≤size es b)
    (bd:size es r+2*t=7*z)
    (links:z≤3→t+1≤z)(four:z=4→t≤4)(five:z=5→t≤6)
    (six:z=6→t≤9)(seven:z=7→t≤12)
    (ba:size es (within a r)≤2*z)(bb:size es (within b r)≤2*z)
    (cross:size es (toggled a (toggled b r))=9):
    let n:=size es a
    let m:=size es b
    let br:=size es (within b r)
    let k:=size es (elsewhere a (toggled b r))
    z≤4 ∧ n≤6 ∧ k+3+3*z=n+t+br ∧ 3+z≤m+t ∧
    (z=4→t=4∧size es r=n+m+9) ∧
    (z≤3→k≤n-4 ∧
      (∀d:Nat,br≤d+2*(z-1)→6≤d+n) ∧
      (br≤2*(z-1)→n=6∧ t+1=z∧ br=2*(z-1))):=by
  have tri:size es r≤size es a+size es b+size es (toggled a (toggled b r)):=by
    unfold size
    rw [←add,←add]
    apply totalLe
    intro e _
    unfold toggled
    cases a e <;>cases b e <;>cases r e <;>decide
  have swap:size es (toggled b (toggled a r))=9:=by
    rw [←cross]
    apply totalCong
    intro x _
    unfold toggled
    cases a x <;>cases b x <;>cases r x <;>rfl
  have u:=partition es a b r
  have v:=partition es b a r
  have p:=bounds z t (size es a) (size es b) (size es (within b r))
     (size es (elsewhere a (toggled b r))) pos small order amount
     (by omega) links four five six seven bb (by omega)
  dsimp only
  exact ⟨p.1,p.2.1,by omega,by omega,by omega,p.2.2.2⟩

/-- After putting the four sites at 0..3, these are precisely the
    radial edges of the projected cube. -/
def isArm (x:Nat)(i:Axis):Bool :=
    decide (min x (step x i)<4 ∧ 2≤i.val ∧ i.val<7)

theorem classify (x:Fin 4)(a b:Axis)(lo:2≤a.val)(hi:a.val<7)
    (other:b.val<7)(diff:a≠b):
    isArm (step x.val b) a = decide (b.val<2) ∧
    isArm x.val b = decide (2≤b.val) ∧
    isArm (step x.val a) b = false :=by
  have tab:∀x:Fin 4,∀a b:Axis,2≤a.val→a.val<7→b.val<7→a≠b→
    isArm (step x.val b) a = decide (b.val<2) ∧
    isArm x.val b = decide (2≤b.val) ∧
    isArm (step x.val a) b = false :=by decide +kernel
  exact tab x a b lo hi other diff

#print axioms classify

/-- The three cancellation counts are on the two internal axes and on
    arm pairs with the same root. They exhaust all cancellations. -/
theorem square (u v f g c:Nat)(hu:u≥9)(hv:v≥9)
    (iu:u+2*f=11)(iv:v+2*g=11)(roots:2*c≤11)
    (all:46+2*(c+f+g)=6*11):False:=by omega
#print axioms pack
#print axioms square
end Nine84
