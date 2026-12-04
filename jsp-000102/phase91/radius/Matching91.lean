import Sharp76

namespace Matching91
open Core75 Fold75 Degree75 Balance75 Bound75 Repair75 Edge76 Budget76
set_option maxHeartbeats 1700000
set_option maxRecDepth 6000

def matching (e:Graph):=∀ x∈V,∀ i j:Axis,on e x i=true → on e x j=true → i=j
def subgraph (r g:Graph):=∀ x∈V,∀ i:Axis,on r x i=true → on g x i=true

private theorem tangent (d:Nat):9≤charge d+2*d:=by
  by_cases t:5≤d
  · omega
  have h:d=0∨d=1∨d=2∨d=3∨d=4:=by omega
  rcases h with h|h|h|h|h <;>subst d <;>decide

theorem slotPrice (g r:Graph) (ok:free g) (k:Axis) (keep:agrees g r k)
    (odd:oddShores r k) (sub:subgraph r g) (x:Nat) (hx:x∈V) (i:Axis)
    (edit:on (extras r g) x i=true) :
    4≤charge (atV (on r) x)+charge (atV (on r) (step x i))+
       2*yes r k (extras r g) (slot x i):=by
  have e:on g x i=true ∧ on r x i=false:=by simpa [extra] using edit
  have ne:i≠k:=by intro h;subst i;rw [keep x hx,e.1] at e; simp at e
  let t:=(on r x k && on r (step x i) k).toNat
  have pair (j:Axis):
      (on r x j).toNat+(on r (step x i) j).toNat+(if j=i then 1 else 0)
       ≤1+(if j=k then t else 0):=by
    by_cases b:j=i
    · subst j;simp [same,e.2,ne]
    by_cases c:j=k
    · subst j;unfold t;cases on r x k <;>cases on r (step x i) k <;>simp [b]
    simp only [if_neg b,if_neg c,Nat.add_zero]
    cases u:on r x j <;>cases v:on r (step x i) j <;>try decide
    have w:on r (step x j) i=true:=by
      have o:=odd x (List.mem_range.mp hx) i j (Ne.symm b) ne c
      unfold shape at o
      rw [u,v,e.2] at o
      cases p:on r (step x j) i
      · rw [p] at o;contradiction
      · rfl
    exact (ok x (List.mem_range.mp hx) i j (Ne.symm b)
          ⟨e.1,sub x hx j u,sub _ (small x i hx) j v,sub _ (small x j hx) i w⟩).elim
  have p:=totalLe axes _ _ (fun j _=>pair j)
  simp only [add,const,axLen,pick axes Sites75.nodup,if_pos (Sites75.member _)]at p
  change atV (on r) x+atV (on r) (step x i)+1≤8+t at p
  have a:=tangent (atV (on r) x)
  have b:=tangent (atV (on r) (step x i))
  have c:yes r k (extras r g) (slot x i)=t:=by simp [yes,tt,Edge76.get,edit,t]
  omega

theorem cost (g r:Graph) (ok:free g) (k:Axis) (keep:agrees g r k)
    (odd:oddShores r k) (sub:subgraph r g) (m:matching (extras r g)) :
    4*delta r g ≤ Q (on r)+2*waste g r k:=by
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
      4*w E (slot x i)≤F x i+F (step x i) i+2*R (slot x i):=by
    cases s:on E x i
    · simp [w,Edge76.get,s]
    · simpa [w,Edge76.get,s,F,same,R] using slotPrice g r ok k keep odd sub x hx i s
  have dir (i:Axis):4*total V (fun x=>w E (slot x i))≤
      2*total V (fun x=>F x i)+2*total V (fun x=>R (slot x i)):=by
    have q:=totalLe V _ _ (localP i)
    simp only [scale,add] at q
    rw [repeatSum (fun x=>F x i) i] at q
    omega
  have a:=totalLe axes _ _ (fun i _=>dir i)
  simp only [scale,add,double,mass] at a
  have b:=totalLe V _ _ one
  rw [swapTotals] at b
  change _ ≤ Q (on r) at b
  change 4*edgeCount E ≤ Q (on r)+2*(_+sum R)
  omega

theorem upper (g r:Graph) (ok:free g) (k:Axis) (keep:agrees g r k)
    (odd:oddShores r k) (sub:subgraph r g) (m:matching (extras r g)):
    edgeCount g≤682:=by
  have a:=cost g r ok k keep odd sub m
  have b:=Budget76.cost g r ok k keep odd
  omega

theorem three (g r:Graph) (ok:free g) (k:Axis) (keep:agrees g r k)
    (odd:oddShores r k) (n:delta g r+delta r g≤3) (m:matching (extras r g)):
    edgeCount g≤682:=by
  by_cases h:683≤edgeCount g
  · have a:=Sharp76.threeDeletions g r ok h k keep odd
    have z:edgeCount (extras g r)=0:=by change delta g r=0;omega
    have sub:subgraph r g:=by
      intro x hx i e
      cases t:on g x i
      · have p:w (extras g r) (slot x i)=1:=by simp [w,Edge76.get,extra,t,e]
        have q:=Edge76.le (single (slot x i) 1) (w (extras g r)) (by
          intro u _;by_cases v:u=slot x i <;>simp [single,v,p])
        rw [singles _ (good x i hx),mass,z] at q
        omega
      · rfl
    exact upper g r ok k keep odd sub m
  · omega

#print axioms upper
#print axioms three
end Matching91
