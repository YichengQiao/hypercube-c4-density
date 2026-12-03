import Confine80
namespace Dim80
open Core75 Bound75 Shared78 Inside79 Confine80
theorem bits(x y:Nat)(hx:x∈V)(hy:y∈V)(all:∀a:Axis,x.testBit a.val=y.testBit a.val):x=y:=by
  apply Nat.eq_of_testBit_eq
  intro a;by_cases z:a<8
  · exact all ⟨a,z⟩
  have b:256≤2^a:=Nat.pow_le_pow_right (by decide :0<2) (show 8≤a by omega)
  have v:x<256:=List.mem_range.mp hx
  have w:y<256:=List.mem_range.mp hy
  have t(o:Nat)(h:o<2^a):o.testBit a=false:=Nat.testBit_lt_two_pow h
  rw [t x (by omega),t y (by omega)]
theorem singleton (m:Mark)(st:∀a,stable m a):volume m≤1:=by
  by_cases z:∃x∈V,m x=true
  · obtain ⟨x,hx,mx⟩:=z
    have q(y:Nat)(hy:y∈V):(m y).toNat≤if y=x then 1 else 0:=by
      cases p:m y
      · exact Nat.zero_le _
      have eq:=bits y x hy hx (fun a=>st a y hy p x hx mx)
      simp [eq]
    have e:=totalLe V _ _ q
    rw [pick V List.nodup_range,if_pos hx]at e
    exact e
  have eq(y:Nat)(hy:y∈V):(m y).toNat=0:=by
    cases p:m y
    · rfl
    exact (z ⟨y,hy,p⟩).elim
  unfold volume;rw [totalCong _ _ _ eq,const];omega
theorem two (m:Mark)(b:Axis)(st:∀a,a≠b→stable m a):volume m≤2:=by
  have q(t:Bool):volume (Square79.side m b t)≤1:=by
    apply singleton
    intro a x hx hit y hy hiy
    have u:m x=true∧x.testBit b.val=t:=by simpa [Square79.side]using hit
    have v:m y=true∧y.testBit b.val=t:=by simpa [Square79.side]using hiy
    by_cases e:a=b
    · subst a;exact u.2.trans v.2.symm
    exact st a e _ hx u.1 _ hy v.1
  have z:=Square79.halves m b
  have x:=q true;have y:=q false;omega
#print axioms two
end Dim80
