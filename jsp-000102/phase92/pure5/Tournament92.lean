import Find91
namespace Tournament92
open Core75 Fold75 Degree75 Bound75 Repair75 Sites75 Sectors76 Matching91 Field76
set_option maxRecDepth 6500
set_option maxHeartbeats 1800000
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


def absent (r:Graph)(k:Axis)(x:Nat):=(H k).filter (fun i=>!(on r x i))
def mass (r:Graph)(k:Axis)(x:Nat):=total (absent r k x) (fun i=>degH (on r) k (step x i))
theorem absent_mem {r:Graph}{k:Axis}{x:Nat}{i:Axis}:
    i∈absent r k x ↔ i≠k ∧ on r x i=false:=by simp [absent,HM]
theorem width (r:Graph)(k:Axis)(x:Nat):
    (absent r k x).length + degH (on r) k x=7:=by
  have e:total (absent r k x) (fun _=>1)=lack (on r) k x:=by
    unfold absent lack
    rw [filtered]
    apply totalCong;intro a _;cases h:on r x a <;>simp [h]
  rw [const,Nat.mul_one]at e
  rw [e];exact missing _ _ _

theorem blocked (g r:Graph)(ok:free g)(k:Axis)(odd:oddShores r k)(sub:subgraph r g)
    (x:Nat)(hx:x∈V)(i j:Axis)(a:i∈absent r k x)(b:j∈H k)
    (mi:on (extras r g) x i=true)(sj:on r x j=true):
    on r (step x i) j=false:=by
  have c:=absent_mem.mp a
  have ne:i≠j:=by intro h;subst j;simp [sj]at c
  have f:=odd x (List.mem_range.mp hx) i j ne c.1 (HM.mp b)
  have gi:on g x i=true:=(Bool.and_eq_true_iff.mp mi).1
  cases e:on r (step x i) j
  · rfl
  have t:on r (step x j) i=true:=by
    cases l:on r (step x j) i
    · simp [shape,even,c.2,sj,e,l]at f
    · rfl
  exact False.elim (ok x (List.mem_range.mp hx) i j ne
      ⟨gi,sub x hx j sj,sub _ (small _ _ hx) j e,sub _ (small _ _ hx) i t⟩)

theorem bound (g r:Graph)(ok:free g)(k:Axis)(keep:agrees g r k)
    (odd:oddShores r k)(sub:subgraph r g)(x:Nat)(hx:x∈V):
    let n:=(absent r k x).length
    let h:=degH (on r) k x
    2*(mass r k x+h*deg (extras r g) x)+n ≤ n*n+2*(n*h):=by
  let S:=absent r k x
  let h:=degH (on r) k x
  let d:=fun i=>(on (extras r g) x i).toNat
  let c:=fun a b=>(on r (step x a) b).toNat
  have nod:S.Nodup:=List.filter_sublist.nodup (HN k)
  have pair(a:Axis)(ha:a∈S)(b:Axis)(hb:b∈S):
      c a b+c b a+(if b=a then 1 else 0)=1:=by
    have m:=absent_mem.mp ha
    have n:=absent_mem.mp hb
    by_cases e:b=a
    · subst b;simp [c,same,m.2]
    have f:=odd x (List.mem_range.mp hx) a b (Ne.symm e) m.1 n.1
    have v:∀s t:Bool,even (false,s,false,t)=false→t.toNat+s.toNat=1:=by decide +kernel
    simp only [shape,m.2,n.2]at f
    simpa only [if_neg e,Nat.add_zero]using v _ _ f
  have row(a:Axis)(ha:a∈S):total S (c a)+total S (fun b=>c b a)+1=S.length:=by
    have v:=totalCong S _ _ (pair a ha)
    simpa only [const,Nat.mul_one,add,pick S nod,if_pos ha]using v
  have t:=totalCong S _ _ row
  rw [const,add,add,const,Nat.mul_one,swapTotals S S (fun a b=>c b a)]at t
  change total S (fun a=>total S (c a))+total S (fun a=>total S (c a))+S.length=S.length*S.length at t
  have cnt:total S d=deg (extras r g) x:=by
    have v:=HV (on (extras r g)) k x
    have z:on (extras r g) x k=false:=by simp [Budget76.extra,keep x hx]
    rw [z]at v
    change total (H k) d+0=deg (extras r g) x at v
    rw [←v,Nat.add_zero]
    unfold S absent
    rw [filtered]
    apply totalCong;intro a _
    cases e:on r x a <;>simp[d,Budget76.extra,e]
  have point(a:Axis)(ha:a∈S):
      degH (on r) k (step x a)+h*d a≤total S (c a)+h:=by
    have cmp(b:Axis)(hb:b∈H k):
        c a b+d a*(on r x b).toNat ≤
          (if !(on r x b) then c a b else 0)+(on r x b).toNat:=by
      cases s:on r x b
      · simp
      cases u:on (extras r g) x a
      · cases f:on r (step x a) b <;>simp[d,u,c,f]
      have l:=blocked g r ok k odd sub x hx a b ha hb u s
      simp[d,u,c,l]
    have w:=totalLe (H k) _ _ cmp
    rw [add,scale,add,←filtered]at w
    change degH (on r) k (step x a)+d a*h≤total S (c a)+h at w
    rw [Nat.mul_comm h (d a)];exact w
  have w:=totalLe S _ _ point
  rw [add,scale,cnt,add,const]at w
  change mass r k x+h*deg (extras r g) x ≤ total S (fun a=>total S (c a))+S.length*h at w
  change 2*(mass r k x+h*deg (extras r g) x)+S.length≤S.length*S.length+2*(S.length*h)
  omega
#print axioms bound

def holes (r:Graph)(k:Axis)(x:Nat):=total (absent r k x) (fun a=>(!on r (step x a) k).toNat)
def localCost (g r:Graph)(k:Axis)(x:Nat):=total (absent r k x) (fun a=>deg (extras r g) (step x a))
theorem low (E:Lab)(x:Nat)(hx:x∈V):5≤atV E x+Q E:=by
  have v:=one V List.nodup_range x hx (fun y=>charge (atV E y))
  change charge (atV E x)≤Q E at v
  have b:=splitCount (E x)
  change atV E x+_=8 at b
  have z:∀d:Fin 9,5≤d.val+charge d.val:=by decide +kernel
  have p:5≤atV E x+charge (atV E x):=z ⟨atV E x,by omega⟩
  omega
theorem lower (g r:Graph)(k:Axis)(sub:subgraph r g)(x:Nat)(hx:x∈V):
    (absent r k x).length*4+holes r k x ≤ mass r k x+localCost g r k x+Q (on g) ∧
    localCost g r k x ≤ delta r g:=by
  let S:=absent r k x
  have sl:S.Sublist axes:=List.Sublist.trans List.filter_sublist List.filter_sublist
  have q(y:Nat)(hy:y∈V):4+(!on r y k).toNat≤
       degH (on r) k y+deg (extras r g) y+charge (deg g y):=by
    have a:=splitD g r sub y hy
    have b:=HV (on r) k y
    change degH (on r) k y+_=deg r y at b
    have u:=splitCount (on g y)
    change deg g y+_=8 at u
    have z:∀d:Fin 9,5≤d.val+charge d.val:=by decide +kernel
    have p:5≤deg g y+charge (deg g y):=z ⟨deg g y,by omega⟩
    cases e:on r y k <;> simp[e]at b ⊢ <;>omega
  have t:=totalLe S _ _ (fun a _=>q _ (small x a hx))
  rw [add,add,add,const]at t
  let u:=fun y=>charge (deg g y)
  let v:=fun y=>if label y=(!label x) then deg (extras r g) y else 0
  have h(f:Nat→Nat):total S (fun i=>f (step x i))≤total V f:=
    Nat.le_trans (sublist _ sl) (gather f x hx)
  have a:=h u
  have b:=h v
  change (absent r k x).length*4+holes r k x≤mass r k x+localCost g r k x+total S (fun i=>u (step x i)) at t
  change total S (fun i=>u (step x i))≤Q (on g) at a
  have z:total V v=delta r g:=oneSide (extras r g) (!label x)
  rw [z]at b
  simp only [v,other,if_true]at b
  change localCost g r k x≤delta r g at b
  omega

theorem unjoined (r:Graph)(k:Axis)(x:Nat)(a:on r x k=false):
    atV (fold (on r) k) x ≤ degH (on r) k x+holes r k x:=by
  have w:=HV (fold (on r) k) k x
  have z:fold (on r) k x k=false:=by simp[fold,a]
  rw [z,Bool.toNat_false,Nat.add_zero]at w
  rw [←w]
  unfold degH holes absent
  rw [filtered,←add]
  apply totalLe;intro i hi
  have ne:=HM.mp hi
  cases b:on r x i <;>cases c:on r (step x i) k <;>simp[fold,a,b,c,ne]

theorem joined (g r:Graph)(k:Axis)(keep:agrees g r k)
    (w:Budget76.waste g r k=0)(x:Nat)(hx:x∈V)(a:on r x k=true):
    deg (extras r g) x ≤ holes r k x:=by
  have s:=HV (on (extras r g)) k x
  have z:on (extras r g) x k=false:=by simp [Budget76.extra,keep x hx]
  rw [z,Bool.toNat_false,Nat.add_zero]at s
  change _=deg (extras r g) x at s
  rw [←s]
  unfold degH holes absent
  rw [filtered]
  apply totalLe;intro i _
  cases b:on (extras r g) x i
  · simp [b]
  have nr:on r x i=false:=by cases c:on r x i <;>simp_all[Budget76.extra]
  have c:on r (step x i) k=false:=by
    cases h:on r (step x i) k
    · rfl
    have v:=Edge76.le (Edge76.single (Edge76.slot x i) 1) (Budget76.yes r k (extras r g)) (by
      intro p _;unfold Edge76.single
      split
      · rename_i e;subst p;simp[Budget76.yes,Budget76.tt,Edge76.get,a,h,b]
      · omega)
    rw [Edge76.singles _ (Edge76.good x i hx)]at v
    unfold Budget76.waste at w
    omega
  simp [b,nr,c]


private theorem ceiling (n h a m : Nat)(width:n+h=7)(small:h≤2)
    (bound:2*(a+h*m)+n≤n*n+2*(n*h)):
    (h=0 ∧ a≤21) ∨ (h=1 ∧ a+m≤21) ∨ (h=2 ∧ a+2*m≤20):=by
  have z:(h=0 ∧ n=7) ∨ (h=1 ∧ n=6) ∨ (h=2 ∧ n=5):=by omega
  rcases z with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>omega

theorem five (g r:Graph)(ok:free g)(k:Axis)(keep:agrees g r k)
    (odd:oddShores r k)(sub:subgraph r g)(size:delta r g=5)
    (qg:Q (on g)=0)(x:Nat)(hx:x∈V):3≤deg r x:=by
  by_cases a:deg r x≤2
  · have u:=HV (on r) k x
    change _=deg r x at u
    have l:=lower g r k sub x hx
    have s:=splitD g r sub x hx
    have t:=low (on g) x hx
    change 5≤deg g x+Q (on g) at t
    have y:=width r k x
    have c:=ceiling _ _ _ _ y (by omega) (bound g r ok k keep odd sub x hx)
    omega
  · omega

theorem fiveOne (g r:Graph)(ok:free g)(k:Axis)(keep:agrees g r k)
    (odd:oddShores r k)(sub:subgraph r g)(size:delta r g=5)
    (qg:Q (on g)≤1)(qf:Q (fold (on r) k)=0)(w:Budget76.waste g r k=0)
    (x:Nat)(hx:x∈V):3≤deg r x:=by
  by_cases a:deg r x≤2
  · have u:=HV (on r) k x
    change _=deg r x at u
    have l:=lower g r k sub x hx
    have s:=splitD g r sub x hx
    have t:=low (on g) x hx
    change 5≤deg g x+Q (on g) at t
    have y:=width r k x
    have c:=ceiling _ _ _ _ y (by omega) (bound g r ok k keep odd sub x hx)
    cases e:on r x k
    · have f:=low (fold (on r) k) x hx
      have b:=unjoined r k x e
      omega
    · rw [e,Bool.toNat_true]at u
      have b:=joined g r k keep w x hx e
      omega
  · omega

#print axioms lower
#print axioms five
#print axioms fiveOne


theorem middle (g r:Graph)(ok:free g)(k:Axis)(keep:agrees g r k)
    (odd:oddShores r k)(sub:subgraph r g)(qg:Q (on g)=0)(x:Nat)(hx:x∈V)
    (h:degH (on r) k x=2)(m:deg (extras r g) x=2):
    4+holes r k x≤localCost g r k x:=by
  have y:=width r k x
  have a:=bound g r ok k keep odd sub x hx
  have l:=lower g r k sub x hx
  have s:(absent r k x).length=5:=by omega
  simp only [s,h,m]at a
  omega
#print axioms middle

end Tournament92
