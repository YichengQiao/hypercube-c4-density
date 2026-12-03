import Large79
namespace LargeChoice79
open Shared78 Core75 Fold75 Degree75 Bound75 Repair75 Orbit78 Boundary78
set_option maxRecDepth 7000
set_option maxHeartbeats 1800000

def large (l:List Axis)(f:Nat→Bool):=∃x∈V,
    bd l f x < 4*min (ct l f x) (64-ct l f x)

theorem shrink (l:List Axis)(sz:l.length=6)(f:Nat→Bool)(z:¬large l f):
    2*volume (Shrink78.select l f)≤part l (slope f):=by
  have bound (x:Nat)(hx:x∈V): 4*ct l (Shrink78.select l f) x≤bd l f x:=by
    rw [Shrink78.counted l f sz x]
    have nope:¬ bd l f x < 4*min (ct l f x) (64-ct l f x):=fun h=>z ⟨x,hx,h⟩
    omega
  have h:=totalLe V _ _ bound
  simp only [scale,ct,bd,times,sz,Boundary78.double] at h
  change 4*(64*volume (Shrink78.select l f))≤64*(2*part l (slope f)) at h
  omega

theorem preferred (i j k:Axis)(ij:i≠j)(ik:i≠k)(jk:j≠k)
    (g r s t:Graph) (ro:oddShores r i)(so:oddShores s j)(to':oddShores t k)
    (total:distance g r+distance g s+distance g t<64)
    (f:Nat→Bool)(hf:potential i j (diff r s) f)
    (small:volume f≤part (common i j) (diff g r)):
    ∃H,allOdd H ∧ distance g H≤distance g r+distance g s:=by
  let H:=stitch r s j f
  have len:distance g H≤distance g r+distance g s:=by
    have c:=cost g r s i j f
    unfold H
    omega
  obtain ⟨a,b⟩:=shores r s i j f hf ro so
  rcases uniform H i j ij a b with odd|evenH
  · exact ⟨H,odd,len⟩
  · have p:=Zero79.opposite i j ij H t evenH
      (fun x hx=>to' x (List.mem_range.mp hx) i j ij ik jk)
    have q:=triangle H t g axes
    simp only [distEq] at q
    omega

theorem dichotomy (i j k:Axis)(ij:i≠j)(ik:i≠k)(jk:j≠k)
    (l:List Axis)(same:(k::l).Perm (common i j))
    (g r s t:Graph) (ro:oddShores r i)(so:oddShores s j)(to':oddShores t k)
    (total:distance g r+distance g s+distance g t<64)
    (f:Nat→Bool)(hf:potential i j (diff r s) f):
    (∃H,allOdd H ∧ distance g H≤distance g r+distance g s) ∨ large (k::l) f:=by
  by_cases z:large (k::l) f
  · exact .inr z
  left
  let a:=Shrink78.select (k::l) f
  have sz:(k::l).length=6:=(same.length_eq).trans (Common78.size i j ij)
  have hb:potential i j (diff r s) a:=fun x hx d hd=>
    (hf x hx d hd).trans (Shrink78.stable _ f d (same.mem_iff.mpr hd) x)
  have vol:2*volume a≤part (common i j) (diff r s):=by
    have h:=shrink (k::l) sz f z
    rw [eqC i j _ _ hf]
    have t:part (k::l) (slope f)=part (common i j) (slope f):=
      Large79.reordering same _
    rw [←t]
    exact h
  have tri:=triangle r s g (common i j)
  by_cases u:volume a≤part (common i j) (diff g r)
  · exact preferred i j k ij ik jk g r s t ro so to' total a hb u
  have rev:diff s r=diff r s:=by funext x d;exact Bool.xor_comm _ _
  have v:volume a≤part (common j i) (diff g s):=by rw [commC];omega
  have hr:potential j i (diff s r) a:=by unfold potential;rw [commC,rev];exact hb
  obtain ⟨H,o,y⟩:=preferred j i k (Ne.symm ij) jk ik g s r t so ro to' (by omega) a hr v
  exact ⟨H,o,by omega⟩

#print axioms dichotomy
end LargeChoice79
