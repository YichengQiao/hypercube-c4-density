import Matching64
import Median64
import Triple63

namespace Center64
open Full62 Lift62 Parity63 Matching64 Median64
set_option maxHeartbeats 6000000
set_option maxRecDepth 18000
private theorem countLen (l : List Nat) (f : Nat→Bool) : total l (fun x=>(f x).toNat)=(l.filter f).length := by
  induction l with
  |nil=>rfl
  |cons x t ih=>cases hh:f x <;> simp [List.filter_cons,total,hh] at ih ⊢ <;>omega
private theorem uniqueFour (g : Graph) (h4 : hist g false 4=1) (at3 : deg g 3=4)
    (x : Nat) (h : x∈shore false) (four : deg g x=4) : x=3 := by
  let f:=fun y=>decide (deg g y=4)
  have n:=countLen (shore false) f
  change hist g false 4=_ at n
  obtain ⟨z,hz⟩:=List.length_eq_one_iff.mp (n.symm.trans h4)
  have sm : 3∈shore false := by decide +kernel
  have m3 : 3∈(shore false).filter f:=List.mem_filter.mpr ⟨sm,by simp [f,at3]⟩
  have mx : x∈(shore false).filter f:=List.mem_filter.mpr ⟨h,by simp [f,four]⟩
  rw [hz] at m3 mx;simp at m3 mx;omega

private theorem rootFilter (l : List Nat) (g : Graph) (p : Pair) (a b : Bool) :
   total (cell l p a b) (h g)=total (l.filter (complete g)) (Triple63.hit p a b) := by
  induction l with
  |nil=>rfl
  |cons x t ih=>
    cases hi : ((x.testBit p.1.val == a) && (x.testBit p.2.val == b)) <;> cases hh : complete g x <;>
      simp [cell,List.filter_cons,hi,hh,total,h,Triple63.hit] at ih ⊢ <;> omega
private theorem markedThree (g : Graph) (p : Pair) (a b : Bool) (roots : Triple63.roots g false=[0,15,51]) :
    marked g false p a b=Triple63.hit p a b 0+Triple63.hit p a b 15+Triple63.hit p a b 51 := by
  unfold marked;rw [rootFilter];change total (Triple63.roots g false) _=_
  rw [roots];simp [total];omega

abbrev Degrees (g : Graph) := ∀x∈shore false,deg g x=4 ∨ deg g x=5 ∨ deg g x=6 ∨ deg g x=8
private theorem localLow (g : Graph) (ds : Degrees g) (h4 : hist g false 4=1) (at3 : deg g 3=4)
    (p : Pair) (hp : p∈pairs) (a b : Bool) :
    faceTotal g false low p a b ≤
    (decide (a=(3:Nat).testBit p.1.val ∧ b=(3:Nat).testBit p.2.val ∧ on g 3 p.1=true ∧ on g 3 p.2=true)).toNat := by
  by_cases ok:a=(3:Nat).testBit p.1.val ∧ b=(3:Nat).testBit p.2.val ∧ on g 3 p.1=true ∧ on g 3 p.2=true
  · simpa [ok] using lowSide g false ds h4 p hp a b
  simp [ok]
  let vs:=cell (shore false) p a b
  have z:=totalCong vs (fun x=>low (localDegree (on g x) p)) (fun _=>0) (by
    intro x hx
    have member:=List.mem_filter.mp hx
    have ea:=Bool.and_eq_true_iff.mp member.2
    have i := Bool.toNat_le (on g x p.1);have j:=Bool.toNat_le (on g x p.2)
    have t:=lost (on g x) p hp
    change localDegree (on g x) p+_+_=deg g x at t
    by_cases small:localDegree (on g x) p≤2
    · have dv:=ds x member.1
      have four:deg g x=4:=by omega
      have cent:=uniqueFour g h4 at3 x member.1 four
      subst x
      have b1 : (on g 3 p.1).toNat=1:=by omega
      have b2 : (on g 3 p.2).toNat=1:=by omega
      exact False.elim (ok ⟨(beq_iff_eq.mp ea.1).symm,(beq_iff_eq.mp ea.2).symm,
        by cases s:on g 3 p.1 <;> simp_all,by cases s:on g 3 p.2 <;> simp_all⟩)
    · simp [low,small])
  rw [const] at z;exact z.trans (Nat.mul_zero _)

private theorem sumCell (a b on1 on2 : Bool) (f : Bool→Bool→Nat) :
   atPair (fun u v=> (f u v%2)*(decide (u=a ∧ v=b ∧ on1=true ∧ on2=true)).toNat) =
       (on1 && on2).toNat*(f a b%2) := by
  cases a <;>cases b <;>cases on1 <;>cases on2 <;> simp [atPair]
private theorem leanFlag (g : Graph) (ds : Degrees g) (h4 : hist g false 4=1) (at3 : deg g 3=4)
    (roots : Triple63.roots g false=[0,15,51]) : tally (markLow g false)≤flags (on g 3) := by
  apply totalLe
  intro p hp
  let a:=(3:Nat).testBit p.1.val;let b:=(3:Nat).testBit p.2.val
  let f:=marked g false p
  let right:=fun u v=>(f u v%2)*(decide (u=a ∧ v=b ∧ on g 3 p.1=true ∧ on g 3 p.2=true)).toNat
  have le (u v : Bool) : markLow g false p u v≤right u v :=
    Nat.mul_le_mul_left _ (localLow g ds h4 at3 p hp u v)
  have sumle:atPair (markLow g false p)≤atPair right := by
    have b0:=le false false;have b1:=le false true;have b2:=le true false;have b3:=le true true
    unfold atPair;omega
  have eq:=sumCell a b (on g 3 p.1) (on g 3 p.2) f
  change atPair right=_ at eq
  rw [eq] at sumle
  have tr:=markedThree g p a b roots
  change f a b=agree p 0+agree p 15+agree p 51 at tr
  rwa [tr] at sumle

/-- Cube-labelled physical statement; the only external combinatorial estimate is SixBound. -/
theorem rare (g : Graph) (free : Full62.free g) (six : SixBound g false) (ds : Degrees g)
    (h4 : hist g false 4=1) (h5 : hist g false 5=89) (h6 : hist g false 6=35) (h8 : hist g false 8=3)
    (roots : Triple63.roots g false=[0,15,51]) : deg g 3=5 ∧ balanced (on g 3) := by
  have odd : oddCount g false=52 := by rw [Triple63.oddFormula g false 0 15 51 roots];decide +kernel
  have mm (x : Nat) (hx : x∈[0,15,51]) : complete g x=true :=
    (List.mem_filter.mp (show x∈Triple63.roots g false from roots ▸ hx)).2
  have lower:=ds 3 (by decide +kernel)
  exact exactFive g free (mm _ (by simp)) (mm _ (by simp)) (mm _ (by simp)) (by omega)
    (fun e=>Nat.le_trans (rareFive g false six ds h4 h5 h6 h8 odd) (leanFlag g ds h4 e roots))
#print axioms rare
end Center64
