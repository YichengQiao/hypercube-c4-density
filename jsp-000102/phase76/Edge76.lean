import Sites75

namespace Edge76
open Core75 Fold75 Degree75 Sites75
set_option maxHeartbeats 1400000
abbrev Key:= Axis × Nat
def slot (x:Nat) (i:Axis) : Key:=(i,if x.testBit i.val then step x i else x)
def lower (d:Axis):=V.filter fun x=> !x.testBit d.val
def valid (e:Key):=e.2∈lower e.1
def value (g:Graph) (e:Key):=on g e.2 e.1
def w (g:Graph) (e:Key):=(value g e).toNat
def sum (f:Key→Nat):=total axes fun i=>total (lower i) fun x=>f (i,x)
theorem mass (g:Graph):sum (w g)=edgeCount g:=rfl
theorem bit (x:Nat) (i:Axis):(step x i).testBit i.val= !(x.testBit i.val):=by
  simp [step,Nat.testBit_xor,Nat.testBit_two_pow]
theorem stay (x:Nat) (i d:Axis) (ne:i≠d):(step x i).testBit d.val=x.testBit d.val:=by
  have e:i.val≠d.val:=fun z=>ne (Fin.ext z)
  simp [step,Nat.testBit_xor,Nat.testBit_two_pow,e]
theorem get (g:Graph) (x:Nat) (i:Axis) : value g (slot x i)=on g x i:=by
  cases h:x.testBit i.val <;>simp [value,slot,h,same]
theorem ends (x:Nat) (i:Axis) : slot (step x i) i=slot x i:=by
  cases h:x.testBit i.val <;>simp [slot,bit,h,twice]
theorem good (x:Nat) (i:Axis) (v:x∈V):valid (slot x i):=by
  cases h:x.testBit i.val <;>simp [valid,slot,lower,bit,h,v,small x i v]
theorem site (p:Key) (h:valid p):p.2∈V:=(List.mem_filter.mp h).1
theorem home (p:Key) (h:valid p):slot p.2 p.1=p:=by
  obtain ⟨i,x⟩:=p
  have e:x.testBit i.val=false:=by simpa using (List.mem_filter.mp h).2
  simp [slot,e]
theorem points (x y:Nat) (i j:Axis) (z:slot x i=slot y j):
    i=j ∧ (x=y ∨ step x i=y):=by
  have e:i=j:=congrArg Prod.fst z
  subst j
  have a:=congrArg Prod.snd z
  cases p:x.testBit i.val <;>cases q:y.testBit i.val <;>simp [slot,p,q] at a
  · exact ⟨rfl,.inl a⟩
  · exact ⟨rfl,.inr (by rw [a,twice])⟩
  · exact ⟨rfl,.inr a⟩
  · exact ⟨rfl,.inl (by rw [←twice x i,a,twice])⟩

theorem plus (f g:Key→Nat):sum (fun t=>f t+g t)=sum f+sum g:=by simp only [sum,add]
theorem le (f g:Key→Nat) (h:∀ e,valid e → f e ≤ g e):sum f≤sum g:=by
  apply totalLe; intro i _
  apply totalLe; intro x hx;exact h (i,x) hx
theorem eq (f g:Key→Nat) (h:∀ e,valid e → f e=g e):sum f=sum g:=by
  apply totalCong;intro i _
  apply totalCong;intro x hx;exact h (i,x) hx

def single (e:Key) (n:Nat) : Key→Nat:=fun p=>if p=e then n else 0
theorem singles (e:Key) (v:valid e) (n:Nat):sum (single e n)=n:=by
  obtain ⟨i,x⟩:=e
  have u (a:Axis) : total (lower a) (fun b=>single (i,x) n (a,b))= if a=i then n else 0:=by
    by_cases t:a=i
    · subst a
      simp only [single,Prod.mk.injEq,true_and,if_true]
      have nd:(lower i).Nodup:=List.nodup_range.filter _
      change x∈lower i at v
      rw [pick _ nd x,if_pos v]
    · simp [single,t,const]
  unfold sum; simp only [u]
  rw [pick axes nodup i,if_pos (member i)]
theorem pair (a b:Key) (u:valid a) (v:valid b) (diff:a≠b) (f:Key→Nat):f a+f b≤sum f:=by
  have t:=le (fun x=>single a (f a) x+single b (f b) x) f
    (by intro t _; by_cases p:t=a <;>by_cases q:t=b <;>simp_all [single])
  rwa [plus,singles a u,singles b v] at t
theorem second (g:Graph) (e:Key) (v:valid e) (size:2≤edgeCount g):
    ∃ t,valid t ∧ t≠e ∧ value g t=true:=by
  apply Classical.byContradiction
  intro no
  have s:=le (w g) (single e 1) (by
    intro t z
    by_cases p:t=e
    · subst t;cases x:value g e <;>simp [single,w,x]
    · have u:value g t=false:=by
        cases h:value g t
        · rfl
        · exact (no ⟨t,z,p,h⟩).elim
      simp [w,u])
  rw [singles e v,mass] at s
  omega

theorem double (f:Key→Nat) :
    total axes (fun i=>total V fun x=>f (slot x i))=2*sum f:=by
  unfold sum
  rw [←scale];apply totalCong;intro i _
  unfold lower;rw [filtered]
  let F:=fun x=>if !x.testBit i.val then f (i,x) else 0
  have p:total V (fun x=>f (slot x i))=total V F + total V (fun x=>F (step x i)):=by
    rw [←add];apply totalCong;intro x _
    cases h:x.testBit i.val <;>simp [F,slot,bit,h]
  rw [repeatSum] at p
  change _=2*total V F
  omega
end Edge76
