import Cut79
import Join78
namespace Zero79
open Shared78 Core75 Fold75 Degree75 Bound75 Repair75
open Join78 (mass massSum diffCount)
set_option maxRecDepth 6000
set_option maxHeartbeats 900000

/-- Two graphs differing in parity on every ij square differ on at least 64 physical edges. -/
theorem opposite (i j:Axis) (ij:i≠j) (r s:Graph)
    (u:∀x∈V,even (shape (on r) i j x)=true)
    (v:∀x∈V,even (shape (on s) i j x)=false) : 64≤distance r s:=by
  have key:∀a b c d x y w z:Bool,even (a,b,c,d)=true → even (x,y,w,z)=false →
      1≤mass (a^^x,b^^y,c^^w,d^^z):=by decide +kernel
  have q(x:Nat)(h:x∈V):1≤mass (shape (diff r s) i j x):=
    key _ _ _ _ _ _ _ _ (u x h) (v x h)
  have ll:=totalLe V _ _ q
  rw [const,vLen] at ll
  change 256*1≤census (diff r s) i j mass at ll
  rw [massSum] at ll
  have ss:=Common78.split i j ij (dir (diff r s))
  rw [diffCount] at ss
  omega

/-- The other costs may sum to as much as 63. -/
theorem oriented (i j k:Axis) (ij:i≠j) (ik:i≠k) (jk:j≠k)
    (g r s t:Graph) (ro:oddShores r i) (so:oddShores s j) (to':oddShores t k)
    (h0:distance g r=0) (order:distance g s≤distance g t)
    (sum63:distance g s+distance g t≤63) :
    ∃H,allOdd H ∧ distance g H≤distance g s:=by
  have ji:=Ne.symm ij
  have z:=Cut79.bound j i ji g s r
  obtain ⟨f,hf,_,cut⟩:=Cut79.choose j i ji s r so ro (by omega)
  let H:=stitch s r i f
  have len:distance g H≤distance g s:=by
    have fst:=triangle s r g (common j i)
    have snd:=BaseTri78.parts j i ji g r
    have thd:=cost g s r j i f
    unfold H
    omega
  obtain ⟨a,b⟩:=shores s r j i f hf so ro
  rcases uniform H i j ij b a with odd|evenH
  · exact ⟨H,odd,len⟩
  · have h:=opposite i j ij H t evenH
      (fun x hx=>to' x (List.mem_range.mp hx) i j ij ik jk)
    have l:=triangle H t g axes
    simp only [distEq] at l
    omega

theorem stronger (i j k:Axis) (ij:i≠j) (ik:i≠k) (jk:j≠k)
    (g r s t:Graph) (ro:oddShores r i) (so:oddShores s j) (to':oddShores t k)
    (h0:distance g r=0) (sum63:distance g s+distance g t≤63) :
    ∃H,allOdd H ∧ distance g H≤min (distance g s) (distance g t):=by
  rcases Nat.le_total (distance g s) (distance g t) with h|h
  · rw [Nat.min_eq_left h]
    exact oriented i j k ij ik jk g r s t ro so to' h0 h sum63
  · rw [Nat.min_eq_right h]
    exact oriented i k j ik ij (Ne.symm jk) g r t s ro to' so h0 h (by omega)

theorem short (i j k:Axis) (ij:i≠j) (ik:i≠k) (jk:j≠k)
    (g r s t:Graph) (ro:oddShores r i) (so:oddShores s j) (to':oddShores t k)
    (h0:distance g r=0) (sum32:distance g s+distance g t≤32) :
    ∃H,allOdd H ∧ 2*distance g H≤distance g s+distance g t:=by
  obtain ⟨H,u,v⟩:=stronger i j k ij ik jk g r s t ro so to' h0 (by omega)
  exact ⟨H,u,by omega⟩
#print axioms opposite
#print axioms stronger
#print axioms short
end Zero79
