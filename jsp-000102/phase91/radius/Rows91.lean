import Matching91
import Ledger80

namespace Rows91
open Core75 Fold75 Bound75 Repair75 Edge76 Ledger80
set_option maxHeartbeats 1000000
set_option maxRecDepth 6000

def residue (W:Graph) (k:Axis):Graph:=fun e=>W e && !(e%8==k.val)
theorem vertical (W:Graph) (k:Axis) (x:Nat):on (residue W k) x k=false:=by
  have eq:addr x k%8=k.val:=by unfold addr;have:=k.isLt;omega
  simp [on,residue,eq]
theorem horizontal (W:Graph) (k:Axis) (i:Axis) (n:i≠k) (x:Nat):
    on (residue W k) x i=on W x i:=by
  have eq:addr x i%8=i.val:=by unfold addr;have:=i.isLt;omega
  have h:i.val≠k.val:=fun t=>n (Fin.ext t)
  simp [on,residue,eq,h]

theorem smallMatching (g W:Graph) (k:Axis) (ok:free g) (rep:represents g W)
    (size:edgeCount (residue W k) ≤3) (m:Matching91.matching (residue W k)):
    edgeCount g≤682:=by
  let U:=residue W k
  let R:=xorWord g U
  have keep:agrees g R k:=by
    intro x _
    change (on g x k ^^ on (residue W k) x k)=on g x k
    simp [vertical]
  have eq (x:Nat) (i:Axis)(n:i≠k):on R x i=on (xorWord g W) x i:=by
    change (on g x i ^^ on (residue W k) x i)=(on g x i ^^ on W x i)
    rw [horizontal _ _ _ n]
  have o:oddShores R k:=by
    intro x hx a b n p q
    have v:=(Ledger80.parity g W).mpr rep x (List.mem_range.mpr hx) a b n
    unfold shape
    rw [eq _ a p,eq _ a p,eq _ b q,eq _ b q]
    exact v
  have d:Shared78.distance g R≤3:=by unfold R;rw [Ledger80.cost];exact size
  have mark(x:Nat)(i:Axis)(t:on (extras R g) x i=true):on U x i=true:=by
    change (on g x i && !(on g x i ^^ on U x i))=true at t
    cases v:on g x i <;>cases h:on U x i <;>simp_all
  exact Matching91.three g R ok k keep o d (fun x hx i j a b=>m x hx i j (mark x i a) (mark x j b))

def word (second:Bool):Graph:=fun e=>
   (e%8==5 && decide (e < if second then 128 else 152)) ||
   (second && (e==364 || e==372 || e==380))

private theorem casesWord (b:Bool) (x:Nat) (i:Axis)
    (h:on (residue (word b) 5) x i=true):
    i=4 ∧ (min x (step x i)=45 ∨ min x (step x i)=46 ∨ min x (step x i)=47):=by
  by_cases p:i=5
  · subst i;rw [vertical] at h;contradiction
  rw [horizontal _ _ _ p]at h
  have q:i.val≠5:=fun t=>p (Fin.ext t)
  have z:addr x i%8≠5:=by unfold addr;have:=i.isLt;omega
  simp [on,word,z]at h
  unfold addr at h
  have t:=i.isLt
  constructor
  · apply Fin.ext;change i.val=4;omega
  · omega

private theorem loc (b:Bool) (e:Key) (v:valid e) (h:value (residue (word b) 5) e=true):
    e=(4,45) ∨ e=(4,46) ∨ e=(4,47):=by
  obtain ⟨i,x⟩:=e
  obtain ⟨p,f⟩:=casesWord b x i h
  subst i
  have T:(step x 4).testBit 4=true:=by
    have a:x.testBit 4=false:=by simpa using (List.mem_filter.mp v).2
    have w:=bit x 4
    change (step x 4).testBit 4= !(x.testBit 4) at w
    simp [a,w]
  have z:step x 4≠45∧step x 4≠46∧step x 4≠47:=by
    refine ⟨?_,?_,?_⟩ <;>intro w <;>rw [w]at T <;>contradiction
  have u:x=45∨x=46∨x=47:=by omega
  rcases u with a|a|a <;>simp [a]

theorem lastTwo (g:Graph) (b:Bool) (ok:free g) (rep:represents g (word b)):
    edgeCount g≤682:=by
  let U:=residue (word b) 5
  have m:Matching91.matching U:=by
    intro x _ i j a d
    exact (casesWord b x i a).1.trans (casesWord b x j d).1.symm
  have bd:edgeCount U≤3:=by
    have n:=Edge76.le (w U) (fun e=>single (4,45) 1 e+single (4,46) 1 e+single (4,47) 1 e) (by
      intro e v
      cases a:value U e
      · simp [w,a]
      · simp only [w,a,Bool.toNat_true]
        rcases loc b e v a with u|u|u <;>simp [single,u])
    have validSlot (x:Nat)(h:x<256)(l:x.testBit 4=false):valid (4,x):=by
      exact List.mem_filter.mpr ⟨List.mem_range.mpr h,by change (!(x.testBit 4))=true;rw [l];rfl⟩
    rw [mass,Edge76.plus,Edge76.plus,singles _ (validSlot 45 (by decide) (by decide)),
      singles _ (validSlot 46 (by decide) (by decide)),singles _ (validSlot 47 (by decide) (by decide))]at n
    exact n
  exact smallMatching g (word b) 5 ok rep bd m

#print axioms smallMatching
#print axioms lastTwo
end Rows91
