import Core75
namespace Join91
open Core75
set_option maxHeartbeats 500000
abbrev Link:=Nat × Axis
def touches (p:Link)(x:Nat):Prop:=p.1=x ∨ step p.1 p.2=x
instance (p:Link)(x:Nat):Decidable (touches p x):=inferInstanceAs (Decidable (_ ∨ _))
def load (p:Link)(x:Nat):Nat:=if touches p x then 1 else 0
def matching (m:List Link):=∀x,total m (fun p=>load p x)≤1
def allowed (G:Graph)(u v p:Link):=p.1<128 ∧ step p.1 p.2<128 ∧ p.2≠7 ∧
    on G p.1 p.2=true ∧ (on G (step p.1 7) p.2=true ∨ p=u ∨ p=v)
def holes (G:Graph)(x:Nat):=(!on G x 7).toNat
def used (G:Graph)(r p:Link):Nat:=if p=r ∧ on G r.1 7=true ∧ on G (step r.1 r.2) 7=true then 1 else 0
private theorem each (xs:List α)(f:α→Nat)(x:α)(h:x∈xs):f x≤total xs f:=by
  induction xs with
  | nil=>simp at h
  | cons z zs ih=>
    change f x≤f z+total zs f
    rcases List.mem_cons.mp h with a|b
    · subst x;omega
    have l:=ih b
    omega
def demand (G:Graph)(p:Link)(x:Nat):=holes G x * load p x
theorem single (G:Graph)(f:free G)(u v p:Link)(a:allowed G u v p):
    1≤total (List.range 128) (demand G p)+used G u p+used G v p:=by
  obtain ⟨i,j,k,b,c⟩:=a
  have hit (x:Nat)(h:x<128)(w:touches p x)(e:on G x 7≠true):
      1≤total (List.range 128) (demand G p):=by
    have t:=each (List.range 128) (demand G p) x (List.mem_range.mpr h)
    have q:on G x 7=false:=by cases t:on G x 7 <;>simp_all
    have val:demand G p x=1:=by simp [demand,holes,load,q,w]
    omega
  by_cases left:on G p.1 7=true
  · by_cases right:on G (step p.1 p.2) 7=true
    · rcases c with c|c|c
      · exact False.elim (f p.1 (by omega) p.2 7 k ⟨b,left,right,c⟩)
      · subst u
        have t:used G p p=1:=by simp [used,left,right]
        omega
      · subst v
        have t:used G p p=1:=by simp [used,left,right]
        omega
    have t:=hit _ j (Or.inr rfl) right
    omega
  have t:=hit _ i (Or.inl rfl) left
  omega
def forced (G:Graph)(r:Link)(m:List Link):=r∈m ∧ on G r.1 7=true ∧ on G (step r.1 r.2) 7=true
private theorem extra (G:Graph)(r:Link)(m:List Link)(q:matching m):
    total m (used G r)≤1 ∧ (total m (used G r)=1→forced G r m):=by
  have l:=totalLe m (used G r) (fun p=>load p r.1) (by
    intro p _
    by_cases c:p=r
    · subst p;unfold used load touches;simp;split <;>omega
    simp [used,c])
  refine ⟨Nat.le_trans l (q _),fun h=>?_⟩
  apply Classical.byContradiction
  intro a
  have u:=totalCong m (used G r) (fun _=>0) (by
    intro p hp
    unfold used
    split
    · rename_i t
      exact False.elim (a ⟨t.1 ▸ hp,t.2⟩)
    rfl)
  rw [h,const]at u
  omega
theorem capacity (G:Graph)(f:free G)(u v:Link)(m:List Link)
    (q:matching m)(a:∀p∈m,allowed G u v p)
    (s:total (List.range 128) (fun x=>(on G x 7).toNat)=85):
    m.length≤45 ∧ (m.length=45→forced G u m ∧ forced G v m):=by
  let t:=List.range 128
  have d:total t (holes G)=43:=by
    have w:=totalCong t (fun x=>(on G x 7).toNat+holes G x) (fun _=>1) (by
      intro x _; unfold holes;dsimp only;cases on G x 7 <;>rfl)
    rw [add,s,const]at w
    have e:t.length=128:=List.length_range
    omega
  have l:=totalLe m (fun _=>1) (fun p=>total t (demand G p)+used G u p+used G v p)
      (fun p h=>single G f u v p (a p h))
  rw [const,add,add,swapTotals]at l
  have r:=totalLe t (fun x=>total m (fun p=>demand G p x)) (holes G) (by
    intro x _
    unfold demand
    dsimp only
    rw [scale]
    exact Nat.le_trans (Nat.mul_le_mul_left _ (q x)) (by simp))
  obtain ⟨g,h⟩:=extra G u m q
  obtain ⟨i,j⟩:=extra G v m q
  exact ⟨by omega,fun w=>⟨h (by omega),j (by omega)⟩⟩
def copies (m:List Link)(r:Link):=total m (fun p=>if p=r then 1 else 0)
theorem multi (G:Graph)(f:free G)(u v:Link)(m:List Link)(k j:Nat)
    (q:∀x,total m (fun p=>load p x)≤k)
    (b:copies m u≤j ∧ copies m v≤j)
    (a:∀p∈m,allowed G u v p)
    (s:total (List.range 128) (fun x=>(on G x 7).toNat)=85):
    m.length≤43*k+2*j:=by
  let t:=List.range 128
  have d:total t (holes G)=43:=by
    have w:=totalCong t (fun x=>(on G x 7).toNat+holes G x) (fun _=>1) (by
      intro x _; unfold holes;dsimp only;cases on G x 7 <;>rfl)
    rw [add,s,const]at w
    have e:t.length=128:=List.length_range
    omega
  have l:=totalLe m (fun _=>1) (fun p=>total t (demand G p)+used G u p+used G v p)
      (fun p h=>single G f u v p (a p h))
  rw [const,add,add,swapTotals]at l
  have r:=totalLe t (fun x=>total m (fun p=>demand G p x)) (fun x=>k*holes G x) (by
    intro x _
    unfold demand
    dsimp only
    rw [scale,Nat.mul_comm k]
    exact Nat.mul_le_mul_left _ (q x))
  rw [scale,d]at r
  have w (x:Link):total m (used G x)≤copies m x:=by
    apply totalLe
    intro p _;dsimp only
    unfold used
    split
    · rename_i t
      simp [t.1]
    omega
  have i:=w u
  have h:=w v
  omega
def addedAt (G:Graph)(X Y:Nat)(p:Link):=p.1<128 ∧ step p.1 p.2<128 ∧ p.2≠7 ∧
    on G p.1 p.2=true ∧ (on G (step p.1 7) p.2=true ∨ touches p X ∨ touches p Y)
/-- Any number of new common edges covered by two sites costs at most two. -/
theorem coverTwo (G:Graph)(f:free G)(X Y:Nat)(m:List Link)
    (q:matching m)(a:∀p∈m,addedAt G X Y p)
    (s:total (List.range 128) (fun x=>(on G x 7).toNat)=85):
    m.length≤45:=by
  let t:=List.range 128
  have d:total t (holes G)=43:=by
    have w:=totalCong t (fun x=>(on G x 7).toNat+holes G x) (fun _=>1) (by
      intro x _; unfold holes;dsimp only;cases on G x 7 <;>rfl)
    rw [add,s,const]at w
    have e:t.length=128:=List.length_range
    omega
  have l:=totalLe m (fun _=>1) (fun p=>total t (demand G p)+load p X+load p Y) (by
    intro p h
    obtain ⟨i,j,k,b,c|c|c⟩:=a p h
    · let w:Link:=(128,7)
      have k0:p≠w:=fun a=>k (congrArg Prod.snd a)
      have u:=single G f w w p ⟨i,j,k,b,Or.inl c⟩
      have t0:used G w p=0:=by simp[used,k0]
      change 1≤total t (demand G p)+used G w p+used G w p at u
      dsimp only;omega
    · dsimp only;rw [show load p X=1 by simp [load,c]];omega
    · dsimp only;rw [show load p Y=1 by simp [load,c]];omega)

  have r:=totalLe t (fun x=>total m (fun p=>demand G p x)) (holes G) (by
    intro x _
    unfold demand
    dsimp only
    rw [scale]
    exact Nat.le_trans (Nat.mul_le_mul_left _ (q x)) (by simp))
  rw [const,add,add,swapTotals]at l
  have i:=q X
  have j:=q Y
  omega
#print axioms coverTwo
#print axioms multi
#print axioms single
#print axioms capacity
end Join91
