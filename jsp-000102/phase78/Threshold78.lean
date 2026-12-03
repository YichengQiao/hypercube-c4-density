import Gauge78
namespace Threshold78
open Gauge78
structure Counts (L tau : Nat) where
  s : Nat
  a : Nat
  b : Nat
  small : s ≤ 15
  sub : a ≤ b
  cap : b ≤ E s
  price : 2*tau+s ≤ L+a
  lower : 7*s ≤ L+2*b
  six : s = 6 → a = 7 → L+1 = 2*tau →
    ∃ e k : Int, 0 = 48-2*(7-e)-2*(12+2*e+k) ∧ 12+e+k ≤ (tau:Int)
  many : (s = 7 ∨ s = 8) → s < a → ∃ e : Nat,
    7*s+e ≤ L+2*b ∧ (b ≤ E (s-1)+e ∨ 48+tau ≤ 2*L)

theorem three (L tau : Nat)
    (account : L ≤ 32 → 2*tau ≤ L ∨ Nonempty (Counts L tau)) :
    min (2*tau) 33 ≤ L := by
  apply Classical.byContradiction
  intro contra
  have short : L ≤ 32 := by omega
  have bad : L < 2*tau := by omega
  rcases account short with h|⟨⟨s,a,b,small,sub,cap,price,lower,six,many⟩⟩
  · omega
  · rcases residual s L tau a b small short bad sub cap price lower with h|h
    · subst s
      change b ≤ 7 at cap
      obtain ⟨e,k,sw,full⟩ := six rfl (by omega) (by omega)
      have hc := equalSix (L:Int) (tau:Int) e k (by omega) sw full
      omega
    · obtain ⟨e,sep,col⟩ := many h (by omega)
      have hc := other s b e L tau h cap sep bad col
      omega
#print axioms three
end Threshold78
