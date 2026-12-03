import Block74
namespace General74
open Full62 Light71 Physical66
set_option maxHeartbeats 1300000

theorem columns (cube : Quarter69.UpperInputs) (g : Graph) (ok : free g)
    (weight : edgeCount g=683) (i : Axis) : 67≤direction g i :=by
  have ex : ∀ a b : Axis, ∃ j : Axis,a≠j ∧ b≠j:=by
    intro a b
    have t : ∀ a b : Fin 8, (a≠0 ∧ b≠0) ∨ (a≠1 ∧ b≠1) ∨ (a≠2 ∧ b≠2):=by decide +kernel
    rcases t a b with e|e|e
    · exact ⟨0,e⟩
    · exact ⟨1,e⟩
    · exact ⟨2,e⟩
  have pair (h : Axis) (hi : h≠i) : 155≤direction g h+direction g i :=by
    obtain ⟨j,hj,ij⟩:=ex h i
    have bound (s : Bool) : interior g h i s ≤264:=by
      rw [interior_eq_shore g h i j s false ⟨hi,hj,ij⟩]
      exact ShoreLower69.ceiling cube g ok h i j s false ⟨hi,hj,ij⟩
    have a:=bound true
    have b:=bound (!true)
    have c:=partition g h i hi true
    omega
  let f:Axis→Nat:=fun h=>if h=i then 1 else 0
  have ones : ∀ j: Axis, total axes (fun h=>if h=j then 1 else 0)=1:=by decide +kernel
  have one : total axes f=1:=ones i
  let t:=direction g i
  have le:=totalLe axes (fun h=>155+(2*t)*f h) (fun h=>direction g h+t+155*f h)
    (fun h _ =>by
      by_cases e:h=i
      · subst h;simp [f,t];omega
      · have :=pair h e
        simpa [f,t,e] using this)
  simp only [Full62.add,Full62.scale,Full62.const,Full62.axesLen,one,Nat.mul_one] at le
  change total axes (direction g)=683 at weight
  unfold t at le
  omega

theorem exact683 (cube : Quarter69.UpperInputs) (g : Graph) (ok : free g)
    (weight : edgeCount g=683) (p : Axis→Bool) :
    ∃ b : Graph, free b ∧ edgeCount b=683 ∧ (∀ d,direction b d=direction g d) ∧
      Block74.doubled b p :=by
  obtain ⟨b,sq,size,two⟩:=Block74.canonical g ok (fun d=>by
     have :=columns cube g ok weight d
     omega) p
  refine ⟨b,sq,?_,size,two⟩
  unfold edgeCount
  rw [funext size]
  exact weight
#print axioms exact683
end General74
