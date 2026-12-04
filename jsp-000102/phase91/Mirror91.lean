import Rows91

namespace Mirror91
open Core75 Fold75 Degree75 Balance75 Bound75 Repair75 Edge76 Budget76
set_option maxHeartbeats 1700000
set_option maxRecDepth 6000

def matching (e:Graph):=∀ x∈V,∀ i j:Axis,on e x i=true → on e x j=true → i=j
def subgraph (r g:Graph):=∀ x∈V,∀ i:Axis,on r x i=true → on g x i=true

def apart (g r:Graph):=∀x∈V,∀i j:Axis,on (extras r g) x i=true →
   on r x j=true → on g x j=true
def bill (g r:Graph)(k i j:Axis)(x:Nat):Nat:=
  if j≠k ∧ j≠i ∧ on (extras r g) x i=true ∧ on (extras g r) (step x j) i=true then 1 else 0
def tax (g r:Graph)(k i:Axis)(x:Nat):=total axes (fun j=>bill g r k i j x)
def sparse (g r:Graph)(k:Axis):=∀x∈V,∀i:Axis,tax r g k i x≤1
private theorem reverseTax (g r:Graph)(k i:Axis):total V (tax g r k i)=total V (tax r g k i):=by
  have pt(j:Axis)(x:Nat):bill g r k i j x=bill r g k i j (step x j):=by
    unfold bill;rw [twice];simp only [and_comm]
  have t(j:Axis):total V (bill g r k i j)=total V (bill r g k i j):=by
    rw [totalCong V _ _ (fun x _=>pt j x),repeatSum]
  unfold tax
  rw [swapTotals V axes,swapTotals V axes]
  exact totalCong axes _ _ (fun j _=>t j)
private theorem bound (g r:Graph)(k:Axis)(al:sparse g r k):
    total axes (fun i=>total V (tax g r k i))≤2*delta g r:=by
  have pt(i:Axis)(x:Nat)(hx:x∈V):tax r g k i x ≤w (extras g r) (slot x i):=by
    cases s:on (extras g r) x i
    · have t(j:Axis):bill r g k i j x=0:=by simp [bill,s]
      unfold tax;rw [totalCong axes _ _ (fun j _=>t j),const];omega
    simpa [w,Edge76.get,s]using al x hx i
  have h:=totalLe axes _ _ (fun i _=>totalLe V (tax r g k i) _ (pt i))
  rw [double,mass]at h
  rw [totalCong axes _ _ (fun i _=>reverseTax g r k i)]
  exact h
private theorem tangent (d:Nat):9≤charge d+2*d:=by
  by_cases t:5≤d
  · omega
  have h:d=0∨d=1∨d=2∨d=3∨d=4:=by omega
  rcases h with h|h|h|h|h <;>subst d <;>decide

theorem slotPrice (g r:Graph) (ok:free g) (k:Axis) (keep:agrees g r k)
    (odd:oddShores r k) (sub:apart g r) (x:Nat) (hx:x∈V) (i:Axis)
    (edit:on (extras r g) x i=true) :
    4≤charge (atV (on r) x)+charge (atV (on r) (step x i))+
       2*yes r k (extras r g) (slot x i)+2*tax g r k i x:=by
  have e:on g x i=true ∧ on r x i=false:=by simpa [extra] using edit
  have ne:i≠k:=by intro h;subst i;rw [keep x hx,e.1] at e; simp at e
  let t:=(on r x k && on r (step x i) k).toNat
  have pair (j:Axis):
      (on r x j).toNat+(on r (step x i) j).toNat+(if j=i then 1 else 0)
       ≤1+(if j=k then t else 0)+bill g r k i j x:=by
    by_cases b:j=i
    · subst j;simp [same,e.2,ne]
    by_cases c:j=k
    · subst j;unfold t;cases on r x k <;>cases on r (step x i) k <;>simp [b]<;>omega
    simp only [if_neg b,if_neg c,Nat.add_zero]
    cases u:on r x j <;>cases v:on r (step x i) j <;>simp only [Bool.toNat_true,Bool.toNat_false] <;>try omega
    have w:on r (step x j) i=true:=by
      have o:=odd x (List.mem_range.mp hx) i j (Ne.symm b) ne c
      unfold shape at o
      rw [u,v,e.2] at o
      cases p:on r (step x j) i
      · rw [p] at o;contradiction
      · rfl
    have z:=sub x hx i j edit u
    have l:=sub _ (small x i hx) i j (by rw [same,edit]) v
    cases d:on g (step x j) i
    · have p:on (extras g r) (step x j) i=true:=by simp [extra,w,d]
      simp [bill,b,c,edit,p]
    exact (ok x (List.mem_range.mp hx) i j (Ne.symm b) ⟨e.1,z,l,d⟩).elim
  have p:=totalLe axes _ _ (fun j _=>pair j)
  simp only [add,const,axLen,pick axes Sites75.nodup,if_pos (Sites75.member _)]at p
  change atV (on r) x+atV (on r) (step x i)+1≤8+t+tax g r k i x at p
  have a:=tangent (atV (on r) x)
  have b:=tangent (atV (on r) (step x i))
  have c:yes r k (extras r g) (slot x i)=t:=by simp [yes,tt,Edge76.get,edit,t]
  omega

theorem cost (g r:Graph) (ok:free g) (k:Axis) (keep:agrees g r k)
    (odd:oddShores r k) (sub:apart g r)(al:sparse g r k) (m:matching (extras r g)) :
    4*delta r g ≤ Q (on r)+2*waste g r k+2*delta g r:=by
  let E:=extras r g
  let R:=yes r k E
  let F:=fun x i=>if on E x i then charge (atV (on r) x) else 0
  have one (x:Nat)(hx:x∈V):total axes (F x)≤charge (atV (on r) x):=by
    by_cases c:∃i,on E x i=true
    · obtain ⟨i,e⟩:=c
      have v (j:Axis):F x j=(if j=i then charge (atV (on r) x) else 0):=by
        by_cases h:j=i
        · subst j;simp [F,e]
        have d:on E x j≠true:=fun f=>h (m x hx j i f e)
        simp [F,d,h]
      rw [totalCong axes _ _ (fun j _=>v j),pick axes Sites75.nodup,if_pos (Sites75.member i)];exact Nat.le_refl _
    · have v(j:Axis):F x j=0:=by
        have d:on E x j≠true:=fun f=>c ⟨j,f⟩
        simp [F,d]
      rw [totalCong axes _ _ (fun j _=>v j),const];omega
  have localP (i:Axis) (x:Nat) (hx:x∈V):
      4*w E (slot x i)≤F x i+F (step x i) i+2*R (slot x i)+2*tax g r k i x:=by
    cases s:on E x i
    · simp [w,Edge76.get,s]
    · simpa [w,Edge76.get,s,F,same,R] using slotPrice g r ok k keep odd sub x hx i s
  have dir (i:Axis):4*total V (fun x=>w E (slot x i))≤
      2*total V (fun x=>F x i)+2*total V (fun x=>R (slot x i))+2*total V (tax g r k i):=by
    have q:=totalLe V _ _ (localP i)
    simp only [scale,add] at q
    rw [repeatSum (fun x=>F x i) i] at q
    omega
  have a:=totalLe axes _ _ (fun i _=>dir i)
  simp only [scale,add,double,mass] at a
  have b:=totalLe V _ _ one
  rw [swapTotals] at b
  change _ ≤ Q (on r) at b
  change 4*edgeCount E ≤ Q (on r)+2*(_+sum R)+2*delta g r
  have h:=bound g r k al
  omega

theorem upper (g r:Graph) (ok:free g) (k:Axis) (keep:agrees g r k)
    (odd:oddShores r k) (sub:apart g r)(al:sparse g r k) (m:matching (extras r g)):
    edgeCount g≤682:=by
  have a:=cost g r ok k keep odd sub al m
  have b:=Budget76.cost g r ok k keep odd
  omega


open Ledger80 Rows91
def thin (U:Graph)(k:Axis):=∀x∈V,∀i:Axis,on U x i=true →
    total axes (fun j=> if j≠i ∧ j≠k ∧ on U (step x j) i=true then 1 else 0)≤1
theorem pattern (g W:Graph)(k:Axis)(ok:free g)(rep:Ledger80.represents g W)
    (m:matching (residue W k))(d:thin (residue W k) k):edgeCount g≤682:=by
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
  have out(x:Nat)(i:Axis)(t:on (extras R g) x i=true):on U x i=true:=by
    change (on g x i && !(on g x i ^^ on U x i))=true at t
    cases v:on g x i <;>cases h:on U x i <;>simp_all
  have into(x:Nat)(i:Axis)(t:on (extras g R) x i=true):on U x i=true:=by
    change ((on g x i ^^ on U x i) && !(on g x i))=true at t
    cases v:on g x i <;>cases h:on U x i <;>simp_all
  have v:apart g R:=by
    intro x hx i j a b
    cases c:on g x j
    · have h:on (extras g R) x j=true:=by simp [extra,b,c]
      have p:=m x hx i j (out _ _ a) (into _ _ h)
      subst i
      simp [extra,b]at a
    rfl
  have z:sparse g R k:=by
    intro x hx i
    unfold tax
    cases p:on (extras g R) x i
    · have a(j:Axis):bill R g k i j x=0:=by simp [bill,p]
      rw [totalCong axes _ _ (fun j _=>a j),const]
      omega
    refine Nat.le_trans (totalLe axes _ _ ?_) (d x hx i (into _ _ p))
    intro j _
    dsimp only
    unfold bill
    split
    · rename_i h
      have b:=out _ _ h.2.2.2
      change on (residue W k) _ _=true at b
      simp [h.1,h.2.1,b]
    omega
  exact upper g R ok k keep o v z (fun x hx i j a b=>m x hx i j (out _ _ a) (out _ _ b))
#print axioms pattern
#print axioms upper
end Mirror91
