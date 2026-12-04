import Bridge91
namespace Price92
open Core75 Fold75 Degree75 Bound75 Repair75 Sites75 Sectors76 Matching91
set_option maxRecDepth 6500
set_option maxHeartbeats 2000000
theorem eqPoint (f g:Nat→Nat)(le:∀x∈V,f x≤g x)(h:total V f=total V g)
    (x:Nat)(hx:x∈V):f x=g x:=by
  by_cases p:f x=g x
  · exact p
  have q(y:Nat)(hy:y∈V):f y+(if y=x then 1 else 0)≤g y:=by
    have u:=le y hy
    by_cases v:y=x
    · subst y;simp only [if_true];omega
    · simp [v,u]
  have t:=totalLe V _ _ q
  rw [add,pick V List.nodup_range,if_pos hx,h] at t
  omega

theorem splitD (g r:Graph)(sub:subgraph r g)(x:Nat)(hx:x∈V):
    deg r x+deg (extras r g) x=deg g x:=by
  unfold deg;rw [←add];apply totalCong; intro i _
  have a:=sub x hx i
  rw [Budget76.extra]
  cases u:on r x i <;>cases v:on g x i <;>simp_all

theorem oneSide (e:Graph)(b:Bool):
    total V (fun x=>if label x=b then deg e x else 0)=edgeCount e:=by
  let f:=fun b x i=>if label x=b then (on e x i).toNat else 0
  have eq (c:Bool)(x:Nat):total axes (f c x)=(if label x=c then deg e x else 0):=by
    by_cases v:label x=c <;> simp [v,deg,f,const]
  have sym (i:Axis):total V (fun x=>f b x i)=total V (fun x=>f (!b) x i):=by
    rw [←repeatSum (fun x=>f b x i) i];apply totalCong;intro x _
    unfold f;rw [other,same];cases b <;>cases label x <;>rfl
  have z:=totalCong axes _ _ (fun i _=>sym i)
  rw [swapTotals axes V,swapTotals axes V]at z
  simp only [eq]at z
  have q(x:Nat):(if label x=b then deg e x else 0)+(if label x=(!b)then deg e x else 0)=deg e x:=by
    cases b <;> cases label x <;>simp
  have y:=totalCong V _ _ (fun x _=>q x)
  rw [add,handshake]at y
  omega


open Balance75 Budget76
theorem rows (g r:Graph)(f:free g)(n:683≤edgeCount g)(k:Axis)
    (b:agrees g r k)(o:oddShores r k)(s:subgraph r g)(a:delta g r=0)(m:delta r g=5):
    let q:=Q (on r)
    let t:=Q (fold (on r) k)
    let y:=waste g r k
    let z:=Q (on g)
    (q=14 ∧ t=2 ∧ y=1 ∧ z=0) ∨ (q=15 ∧ t=7 ∧ y=0 ∧ z=0) ∨
    (q=16 ∧ t=0 ∧ y=0 ∧ z≤1):=by
  have l:=Sparse91.drop g r f k b o s a
  have c:=Budget76.cost g r f k b o
  have j:=Sectors76.entire r k o
  obtain ⟨z,u⟩:=Bridge91.vertical r k true
  obtain ⟨w,h⟩:=Bridge91.vertical r k false
  change verFaces (on r) k solid=8*z at u
  change verFaces (on r) k twin=8*w at h
  have e:=Balance75.identity r k
  have i:=oddFold r k o
  have di:=Bridge91.noDn r k o
  dsimp only at j e ⊢
  have par:(Q (on r)+(Q (on r)+Q (fold (on r) k))/6)%2=0:=by omega
  clear e i di h u
  have pp:(Q (on r)+Q (fold (on r) k))/6=2 ∨ (Q (on r)+Q (fold (on r) k))/6=3:=by omega
  rcases pp with pp|pp <;> omega

def half (b:Bool)(f:Nat→Nat):=total V fun x=>if label x=b then f x else 0
theorem both (f:Nat→Nat):half true f+half false f=total V f:=by
  unfold half;rw [←add];apply totalCong;intro x _;cases label x<;>simp
def chargeG (g:Graph)(x:Nat):=charge (deg g x)
def internal (M:Graph)(x:Nat):=if 2≤deg M x then 1 else 0
theorem count (M:Graph)(b:Bool)(s:edgeCount M=5):half b (internal M)≤2:=by
  have a:=oneSide M b
  have h:2*half b (internal M)≤half b (deg M):=by
    unfold half;rw [←scale];apply totalLe;intro x _
    unfold internal; split
    · split<;>omega
    omega
  change half b (deg M)=edgeCount M at a
  omega
set_option maxHeartbeats 85000
theorem splitHalf (g:Graph)(k:Axis)(b:Bool):
    half b (chargeG g)=sectorQ (on g) k true b+sectorQ (on g) k false b:=by
  unfold sectorQ part
  rw [filtered,filtered]
  unfold half
  rw [←splitShore k true]
  simp only [Bool.not_true,beq_iff_eq,chargeG]
  rfl
theorem budget (g:Graph)(k:Axis)(o:oddShores g k)(b:Bool):
    2*half b (chargeG g)≤Q (on g)+Q (fold (on g) k):=by
  rw [splitHalf g k b]
  have u:=bounds g k o true b
  have v:=bounds g k o false b
  have h(E:Lab):shoreQ E k true+shoreQ E k false=Q E:=splitShore _ true _
  have p:=h (on g);have q:=h (fold (on g) k)
  dsimp only at u v;omega
#print axioms rows
#print axioms budget
end Price92
