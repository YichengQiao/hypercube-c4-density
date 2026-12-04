import Sharp76

namespace Lateral91
open Core75 Fold75 Degree75 Balance75 Bound75 Repair75 Edge76 Budget76
set_option maxHeartbeats 1700000
set_option maxRecDepth 6000

def matching (e:Graph):=∀ x∈V,∀ i j:Axis,on e x i=true → on e x j=true → i=j
def subgraph (r g:Graph):=∀ x∈V,∀ i:Axis,on r x i=true → on g x i=true

def clean (g r:Graph)(k:Axis):=
  ∀x∈V,∀i j:Axis, i≠j → j≠k → on (extras r g) x i=true →
    on r (step x j) i=true → on g (step x j) i=true
def aligned (g r:Graph):=∀x∈V,∀i j l:Axis,
  on (extras r g) x i=true → on (extras g r) x j=true →
  on (extras r g) (step x j) l=true → i=l
def incident (E:Graph)(x:Nat):=∃i:Axis,on E x i=true
noncomputable def pay (g r:Graph)(x:Nat)(j:Axis):Nat:=by
  classical
  exact if incident (extras r g) x ∧ ¬incident (extras r g) (step x j)
      then (on (extras g r) x j).toNat else 0
noncomputable def tax (g r:Graph)(x:Nat):=total axes (pay g r x)
private theorem payOne (g r:Graph)(x:Nat)(hx:x∈V)(i j:Axis)(al:aligned g r)
    (e:on (extras r g) x i=true)(w:on r (step x j) i=true)
    (a:on (extras g r) x j=true):pay g r x j=1:=by
  have no:¬ incident (extras r g) (step x j):=by
    rintro ⟨l,h⟩
    have d:=al x hx i j l e a h
    subst l
    simp [extra,w] at h
  have yes:incident (extras r g) x:=⟨i,e⟩
  simp [pay,yes,no,a]
private theorem bound (g r:Graph):total V (tax g r)≤delta g r:=by
  have one (x:Nat)(j:Axis):pay g r x j+pay g r (step x j) j≤w (extras g r) (slot x j):=by
    unfold pay w
    rw [Edge76.get,twice,same]
    by_cases a:incident (extras r g) x<;>by_cases b:incident (extras r g) (step x j)<;>simp [a,b]
  have t(j:Axis):2*total V (fun x=>pay g r x j)≤total V (fun x=>w (extras g r) (slot x j)):=by
    have h:=totalLe V _ _ (fun x _=>one x j)
    rw [add,repeatSum (fun x=>pay g r x j) j] at h
    omega
  have h:=totalLe axes _ _ (fun j _=>t j)
  rw [scale,double,mass,swapTotals]at h
  change 2*total V (tax g r)≤2*delta g r at h
  omega
private theorem tangent (d:Nat):9≤charge d+2*d:=by
  by_cases t:5≤d
  · omega
  have h:d=0∨d=1∨d=2∨d=3∨d=4:=by omega
  rcases h with h|h|h|h|h <;>subst d <;>decide

theorem slotPrice (g r:Graph) (ok:free g) (k:Axis) (keep:agrees g r k)
    (odd:oddShores r k) (sub:clean g r k)(al:aligned g r) (x:Nat) (hx:x∈V) (i:Axis)
    (edit:on (extras r g) x i=true) :
    4≤charge (atV (on r) x)+charge (atV (on r) (step x i))+
       2*yes r k (extras r g) (slot x i)+2*(tax g r x+tax g r (step x i)):=by
  have e:on g x i=true ∧ on r x i=false:=by simpa [extra] using edit
  have ne:i≠k:=by intro h;subst i;rw [keep x hx,e.1] at e; simp at e
  let t:=(on r x k && on r (step x i) k).toNat
  have pair (j:Axis):
      (on r x j).toNat+(on r (step x i) j).toNat+(if j=i then 1 else 0)
       ≤1+(if j=k then t else 0)+pay g r x j+pay g r (step x i) j:=by
    by_cases b:j=i
    · subst j;simp [same,e.2,ne]<;>omega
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
    have d:=sub x hx i j (Ne.symm b) c edit w
    cases z:on g x j
    · have y:=payOne g r x hx i j al edit w (by simp [extra,z,u])
      omega
    cases l:on g (step x i) j
    · have h:on r (step (step x i) j) i=true:=by rw [commute,same,w]
      have y:=payOne g r (step x i) (small x i hx) i j al (by rw [same,edit]) h (by simp [extra,l,v])
      omega
    exact (ok x (List.mem_range.mp hx) i j (Ne.symm b) ⟨e.1,z,l,d⟩).elim
  have p:=totalLe axes _ _ (fun j _=>pair j)
  simp only [add,const,axLen,pick axes Sites75.nodup,if_pos (Sites75.member _)]at p
  change atV (on r) x+atV (on r) (step x i)+1≤8+t+tax g r x+tax g r (step x i) at p
  have a:=tangent (atV (on r) x)
  have b:=tangent (atV (on r) (step x i))
  have c:yes r k (extras r g) (slot x i)=t:=by simp [yes,tt,Edge76.get,edit,t]
  omega

theorem cost (g r:Graph) (ok:free g) (k:Axis) (keep:agrees g r k)
    (odd:oddShores r k) (sub:clean g r k)(al:aligned g r) (m:matching (extras r g)) :
    4*delta r g ≤ Q (on r)+2*waste g r k+2*delta g r:=by
  let E:=extras r g
  let R:=yes r k E
  let F:=fun x i=>if on E x i then (charge (atV (on r) x)+2*tax g r x) else 0
  have one (x:Nat)(hx:x∈V):total axes (F x)≤(charge (atV (on r) x)+2*tax g r x):=by
    by_cases c:∃i,on E x i=true
    · obtain ⟨i,e⟩:=c
      have v (j:Axis):F x j=(if j=i then (charge (atV (on r) x)+2*tax g r x) else 0):=by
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
    · have h:=slotPrice g r ok k keep odd sub al x hx i s
      simp only [w,Edge76.get,s,F,same,R,if_true,Bool.toNat_true] 
      unfold E
      omega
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
  rw [add,scale]at b
  change _ ≤ Q (on r)+2*total V (tax g r) at b
  have h:=bound g r
  change 4*edgeCount E ≤ Q (on r)+2*(_+sum R)+2*delta g r
  omega

theorem upper (g r:Graph) (ok:free g) (k:Axis) (keep:agrees g r k)
    (odd:oddShores r k) (sub:clean g r k)(al:aligned g r) (m:matching (extras r g)):
    edgeCount g≤682:=by
  have a:=cost g r ok k keep odd sub al m
  have b:=Budget76.cost g r ok k keep odd
  omega


theorem parallel (g r:Graph)(ok:free g)(k i:Axis)(keep:agrees g r k)(odd:oddShores r k)
    (out:∀x∈V,∀a:Axis,on (extras r g) x a=true→a=i)
    (back:∀x∈V,on (extras g r) x i=false):edgeCount g≤682:=by
  have c:clean g r k:=by
    intro x hx a b _ _ e w
    have y:=out x hx a e
    subst a
    have t:=back _ (small x b hx)
    simpa [extra,w] using t
  have m:matching (extras r g):=fun x hx a b e u=>(out x hx a e).trans (out x hx b u).symm
  have l:aligned g r:=fun x hx a b j e _ z=>(out x hx a e).trans (out _ (small x b hx) j z).symm
  exact upper g r ok k keep odd c l m
#print axioms parallel
#print axioms upper
end Lateral91
