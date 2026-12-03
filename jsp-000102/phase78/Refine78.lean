import Twin78
namespace Refine78
open Shared78 Core75 Fold75 Degree75 PairBase78
set_option maxRecDepth 4200
set_option maxHeartbeats 950000
def p (u:Nat):=Price78.p 6 u
theorem tariffs (u:Nat)(h:u≤64):
    let c:=p u
    let v:=min u (64-u)
    (c≤15 → 14*v≤3*c) ∧ (c≤21 → 4*v≤c) ∧ (c≤23 → 11*v≤3*c):=by
  have z:∀k:Fin 65,let c:=p k.val
            let v:=min k.val (64-k.val)
            (c≤15 → 14*v≤3*c) ∧ (c≤21 → 4*v≤c) ∧ (c≤23 → 11*v≤3*c):=by decide +kernel
  exact z ⟨u,by omega⟩
theorem price (l d:Nat)(d0:d≤26)(a:3*l≤d)(b:d≤23→11*l≤3*d)(c:d≤21→4*l≤d)
    (e:d≤15→14*l≤3*d)(f:d<6→l=0):p l≤d:=by
  have z:∀x:Fin 9,∀y:Fin 27,let l:=x.val;let d:=y.val
         3*l≤d → (d≤23→11*l≤3*d)→(d≤21→4*l≤d)→(d≤15→14*l≤3*d)→(d<6→l=0)→ p l≤d:=by
    decide +kernel
  exact z ⟨l,by omega⟩ ⟨d,by omega⟩ a b c e f
theorem select (i j:Axis)(ne:i≠j)(f:Nat→Bool)(q:part (common i j) (slope f)≤26):
    ∃ t,potential i j (slope f) t ∧ volume t≤8 ∧
      3*volume t≤part (common i j) (slope f) ∧ p (volume t)≤part (common i j) (slope f):=by
  let L:=common i j
  have nd:L.Nodup:=List.filter_sublist.nodup Sites75.nodup
  have n:L.length=6:=Common78.size i j ne
  have b:=Shrink78.aggregate L nd n f
  change part L _≤26 at q
  have h:=b 3 1 (fun u v e=>by have t:=Price78.medium u v (by omega);omega)
  have q0:3*volume (Shrink78.select L f)≤part L (slope f):=by omega
  refine ⟨Shrink78.select L f,fun x _ a m=>Shrink78.stable L f a m x,by omega,q0,?_⟩
  change _ ≤ part L (slope f)
  refine price _ _ q q0 ?_ ?_ ?_ ?_
  · intro m
    exact b 11 3 (fun u v e=>(tariffs u v).2.2 (Nat.le_trans e m))
  · intro m
    have t:=b 4 1 (fun u v e=>by have h:4*min u (64-u)≤Price78.p 6 u:=(tariffs u v).2.1 (Nat.le_trans e m);omega)
    omega
  · intro m
    exact b 14 3 (fun u v e=>(tariffs u v).1 (Nat.le_trans e m))
  · intro m
    have w:=b 1 0 (fun u v e=>by have t:=(Price78.small u v (by omega)).2;omega)
    omega
#print axioms select
end Refine78
