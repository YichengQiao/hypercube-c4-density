import Ledger80

namespace Projected81
open Core75 Fold75 Degree75 Shared78 Project80 Columns79 Orbit78 Boundary78
set_option maxHeartbeats 900000
set_option maxRecDepth 4900

def mark (g H:Graph)(i:Axis):=fun x=>diff g H x i
theorem equalBit (g H:Graph)(i:Axis)(x:Nat):mark g H i (step x i)=mark g H i x:=by
  simp [mark,diff,same]
theorem nd (i:Axis):(i::plane i).Nodup:=by
  apply List.nodup_cons.mpr
  exact ⟨by simp [plane],Sites75.nodup.filter _⟩

theorem side (f:Nat→Bool)(i:Axis)(tie:∀x,f (step x i)=f x)(x:Nat)(hx:x∈V):
    2*ct (plane i) f x=volume f:=by
  let l:=i::plane i
  have a:=limited l (nd i) x hx (fun y=>(f y).toNat)
  have b:=limited l (nd i) x hx (fun y=>(!f y).toNat)
  have pair(t:Bool):t.toNat+(!t).toNat=1:=by cases t <;>rfl
  have n:l.length=8:=by simp [l,seven]
  have c:ct l f x+ct l (fun y=> !f y) x=256:=by
    unfold ct;rw [←mix];simp only [pair,Orbit78.uniform,n]
  have d:volume f+volume (fun y=> !f y)=256:=by
    unfold volume;rw [←add];simp only [pair,const];rfl
  change ct l f x≤volume f at a
  change ct l (fun y=> !f y) x≤volume (fun y=> !f y) at b
  have t:ct (plane i) f (step x i)=ct (plane i) f x:=by
    unfold ct;rw [←shift];simp only [tie]
  have u:ct l f x=ct (plane i) f x+ct (plane i) f (step x i):=rfl
  omega

theorem boundary (g H:Graph)(i:Axis):
    2*Boundary80.p (colCost g H i)≤part (plane i) (slope (mark g H i)):=by
  let f:=mark g H i
  have size:volume f=2*colCost g H i:=Columns79.price g H i
  have a(x:Nat)(hx:x∈V):2*Boundary80.p (colCost g H i)≤bd (plane i) f x:=by
    have h:=side f i (equalBit g H i) x hx
    have e:ct (plane i) f x=colCost g H i:=by omega
    rw [←e];exact Boundary80.lower7 _ _ (seven i) _
  have w:=totalLe V _ _ a
  simp only [const,bd,times,seven,Boundary78.double] at w
  change 256*(2*Boundary80.p (colCost g H i))≤128*(2*part (plane i) (slope (mark g H i))) at w
  omega

#print axioms boundary
end Projected81
