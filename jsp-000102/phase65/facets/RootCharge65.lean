import Charge65
import Triple63
namespace RootCharge65
open Full62 Lift62 Parity63 Triple63 Charge65
set_option maxHeartbeats 16000000
set_option maxRecDepth 40000
private theorem allAxes (j : Axis) : j∈axes := by decide +revert +kernel

def reference (r : Fin 20) : Graph := fun e=>
  if e%8=7 then false else Dense64.atEdge r.val (e/8) (e%8)
def around (r : Fin 20) (u : Bool) (p : Pair) (a b : Bool) : Nat :=
  if p.2.val=7 ∧ b=false then
    let vs:=cell (shore u) p a b
    let get:=fun f=>total vs (fun x=>f (localDegree (on (reference r) x) p))
    316+4*get low+2*get isFull-2*get c3
  else 0
private theorem someMissing : ∀r : Fin 20,∀x : Fin 128,
    (List.finRange 7).any (fun i=> !(on (reference r) x.val ⟨i.val,by omega⟩))=true := by native_decide
private theorem location (u : Bool) (p : Pair) (a : Bool) :
    p.2.val=7 → ∀x∈cell (shore u) p a false,x<128 := by
  have q : ∀u : Bool, ∀i j : Axis, ∀a : Bool, j.val=7 →
     (cell (shore u) (i,j) a false).all (fun x=>decide (x<128))=true := by native_decide
  intro hp x hx
  exact of_decide_eq_true (List.all_eq_true.mp (q u p.1 p.2 a hp) x hx)
theorem exactScore : ∀r : Fin 20,∀side : Bool,
    total pairs (fun p=>atPair (around r side p))=
      (if r.val=0 ∨ r.val=9 then 108 else if r.val≤4 then 126 else 144) := by native_decide

/-- The equality hypothesis checks only real edges within the specified seven-face. -/
theorem physicalDebit (r : Fin 20) (g : Graph) (u : Bool) (six : SixBound g u)
    (agree : ∀x<128,∀i : Axis,i.val<7 → on g x i=on (reference r) x i) : paid g u (around r u) := by
  intro p hp a b
  have q:=sixPrice g u six p hp a b
  by_cases sel:p.2.val=7 ∧ b=false
  · obtain ⟨hi,rfl⟩:=sel
    let vs:=cell (shore u) p a false
    have loc : ∀x∈vs,x<128:=location u p a hi
    have eq (x : Nat) (mem : x∈vs) :
        localDegree (on g x) p=localDegree (on (reference r) x) p := by
      apply totalCong
      intro i inside
      have sel := (List.mem_filter.mp inside).2
      simp at sel
      have ne : i.val≠p.2.val := fun he=>sel.2 (Fin.ext he)
      have bound : i.val<7 := by omega
      rw [agree x (loc x mem) i bound]
    have coef (f : Nat→Nat) : total vs (fun x=>f (localDegree (on g x) p))=
        total vs (fun x=>f (localDegree (on (reference r) x) p)) :=
      totalCong _ _ _ (fun x hx=>congrArg f (eq x hx))
    have zero: marked g u p a false=0 := by
      have z:=totalCong vs (h g) (fun _=>0) (by
        intro x hx
        obtain ⟨i,_,miss⟩:=List.any_eq_true.mp (someMissing r ⟨x,loc x hx⟩)
        simp at miss
        let j : Axis:=⟨i.val,by omega⟩
        have off : on g x j=false := (agree x (loc x hx) j i.isLt).trans miss
        cases hc : complete g x with
        |false=>simp [h,hc]
        |true=>
          have m : j∈axes := allAxes j
          have yes:=List.all_eq_true.mp hc j m
          simp_all)
      rw [const] at z;simpa [marked,vs] using z
    dsimp only at q ⊢
    change 2*total vs _+3*(marked g u p a false%2)+3*marked g u p a false ≤
             316+4*total vs _+2*total vs _ at q
    simp only [around,hi,true_and,if_true,zero,Nat.zero_mod,Nat.mul_zero,Nat.add_zero] at q ⊢
    change 2*total vs _+(316+4*total vs _+2*total vs _-2*total vs _)≤316+4*total vs _+2*total vs _
    rw [coef c3,coef low,coef isFull] at q ⊢
    omega
  · simpa [around,sel] using q

theorem noThreeOnShore (r : Fin 20) (g : Graph) (u : Bool) (sq : free g)
    (edges : total (shore u) (deg g)=683) (six : SixBound g u)
    (agree : ∀x<128,∀i : Axis,i.val<7 → on g x i=on (reference r) x i) :
    fullCount g u≠3 := by
  intro num
  obtain ⟨x,y,z,rs,_,_,_⟩:=threeFullCount g sq u edges six num
  have nd: (roots g u).Nodup:= (List.nodup_range.filter _).filter _
  rw [rs] at nd
  simp at nd
  have geo:=threeGeometry g u x y z rs (separated g sq u x y (rs ▸ by simp) (rs ▸ by simp) nd.1.1)
    (separated g sq u x z (rs ▸ by simp) (rs ▸ by simp) nd.1.2)
    (separated g sq u y z (rs ▸ by simp) (rs ▸ by simp) nd.2)
  have score:=exactScore r u
  have bound : 108≤total pairs (fun p=>atPair (around r u p)) := by
    rw [score];split <;> (try split) <;> decide
  exact noThree g u edges _ (physicalDebit r g u six agree) bound num geo.1
#print axioms exactScore
#print axioms physicalDebit
#print axioms noThreeOnShore
end RootCharge65
