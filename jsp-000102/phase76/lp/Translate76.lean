import Std
namespace Translate76

def overlap (x:Nat):Int:= ((x*(x-1)/2:Nat):Int)
theorem tangents (x:Nat)(small:x≤6) :
    0≤overlap x ∧ (x:Int)-1≤overlap x ∧ 2*x-3≤overlap x ∧ 3*x-6≤overlap x:=by
  have p:∀ z:Fin 7,let x:=z.val;0≤overlap x ∧ (x:Int)-1≤overlap x ∧
     2*(x:Int)-3≤overlap x ∧ 3*(x:Int)-6≤overlap x:=by decide +kernel
  exact p ⟨x,by omega⟩

def t (a b c d:Nat):Int:=(a:Int)+b+c+d
def P (r a b c d:Nat):Int:=((r:Int)-1)*((r:Int)-t a b c d)+
  overlap a+overlap b+overlap c+overlap d

theorem ordinary (r a b c d s:Nat)(r6:r≤6)(A:a≤r)(B:b≤r)(C:c≤r)(D:d≤r)
    (red:r≤a+b+s)(sr:s≤r):
    (r:Int)-2 ≤ P r a b c d+4*(t a b c d-r)+3*s:=by
  have e:=tangents a (by omega)
  have f:=tangents b (by omega)
  have g:=tangents c (by omega)
  have h:=tangents d (by omega)
  have split:r=0∨r=1∨r=2∨r=3∨r=4∨r=5∨r=6:=by omega
  rcases split with u|u|u|u|u|u|u <;>subst r <;> simp [P,t] <;>omega

theorem hole (r a b c d s:Nat)(r6:r≤6)(A:a≤r)(B:b≤r)(C:c≤r)(D:d≤r)
    (empty:r=1→t a b c d=0→1≤s):
    (r:Int) ≤ P r a b c d+2*t a b c d+s:=by
  have e:=tangents a (by omega)
  have f:=tangents b (by omega)
  have g:=tangents c (by omega)
  have h:=tangents d (by omega)
  have split:r=0∨r=1∨r=2∨r=3∨r=4∨r=5∨r=6:=by omega
  unfold t at empty
  rcases split with u|u|u|u|u|u|u <;>subst r <;>simp [P,t] <;>omega

-- Totals refer to both classes of roots. The underlying incidence
-- equations and the diagonal sum are inputs to this aggregate step.
theorem bound (S delta L rT rI tT tI sT sI pT pI:Int)
    (rn:rT+rI=6*S)(defect:2*(tT-rT)+tI ≤ 2*(384+6*S-L))
    (error:sT+sI≤6*delta)(nn:0≤sI)
    (diag:pT+pI≤0)
    (a:rT-2*(64-S)≤pT+4*(tT-rT)+3*sT)
    (b:rI≤pI+2*tI+sI):
    2*L≤832+8*S+9*delta:=by omega

theorem gap (S delta broken:Int)(inc:2*S=40+broken)
    (div:delta=64+S-85)(cost:2*510≤832+8*S+9*delta):
    12≤2*broken:=by omega

#print axioms ordinary
#print axioms hole
#print axioms bound
#print axioms gap
end Translate76
