import FourCycle91
import Sectors76
import Matching91

namespace Find91
open Core75 Fold75 Degree75 Bound75 Repair75 Sites75 Sectors76 Matching91
set_option maxRecDepth 6500
set_option maxHeartbeats 1800000

private theorem eqPoint (f g:Nat→Nat)(le:∀x∈V,f x≤g x)(h:total V f=total V g)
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

private theorem splitD (g r:Graph)(sub:subgraph r g)(x:Nat)(hx:x∈V):
    deg r x+deg (extras r g) x=deg g x:=by
  unfold deg;rw [←add];apply totalCong; intro i _
  have a:=sub x hx i
  rw [Budget76.extra]
  cases u:on r x i <;>cases v:on g x i <;>simp_all

private theorem oneSide (e:Graph)(b:Bool):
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

private def alive (e:Graph)(x:Nat):=if deg e x>0 then 1 else 0
private theorem crowded (e:Graph)(k:Axis)(empty:∀x∈V,on e x k=false)
    (x:Nat)(hx:x∈V)(pos:0<deg e x):
    deg e x+1≤total (shore k (x.testBit k.val)) (alive e):=by
  let mark:=fun y=>if y≠x ∧ y.testBit k.val=x.testBit k.val then alive e y else 0
  have p(i:Axis):(on e x i).toNat≤mark (step x i):=by
    cases a:on e x i
    · simp
    have ne:i≠k:=by intro f;subst i;rw [empty x hx]at a;contradiction
    have z:=Sites75.one axes nodup i (member i) (fun j=>(on e (step x i) j).toNat)
    rw [same,a]at z
    change 1≤deg e (step x i) at z
    simp [mark,Ne.symm (stepNe x i),side x i k ne,alive,show 0<deg e (step x i) by omega]
  have h:=totalLe axes _ _ (fun i _=>p i)
  change deg e x ≤ _ at h
  have g:=gather mark x hx
  have u:total V mark+1=total (shore k (x.testBit k.val)) (alive e):=by
    have f:=pick V List.nodup_range x (fun _=>1)
    rw [if_pos hx]at f
    unfold shore;rw [filtered,←f,←add];apply totalCong;intro y _
    by_cases a:y=x
    · subst y;simp [mark,alive,pos]
    · simp [mark,a]
  omega

private theorem extract (g r:Graph)(ok:free g)(sub:subgraph r g)(size:delta r g=4)
    (qr:Q (on r)=12)(lo:∀x∈V,2≤deg r x)(original:∀x∈V,5≤deg g x ∧ deg g x≤6)
    (bad:∀e:Graph,edgeCount e=4 → (∀x∈V,deg e x=0 ∨ deg e x=2) → free e → False):
    ∃x∈V,deg r x=2:=by
  let E:=extras r g
  have a:free E:=by
    intro x hx i j n ⟨u,v,w,t⟩
    have f(y:Nat)(b:Axis)(s:on E y b=true):on g y b=true:=by
      change (on g y b && !on r y b)=true at s
      exact (Bool.and_eq_true_iff.mp s).1
    exact ok x hx i j n ⟨f _ _ u,f _ _ v,f _ _ w,f _ _ t⟩
  apply Classical.byContradiction;intro no
  have cond (x:Nat)(hx:x∈V):2*charge (deg r x)≤3*deg E x ∧
      (2*charge (deg r x)=3*deg E x → deg E x=0 ∨ deg E x=2):=by
    have p:deg r x≠2:=fun w=>no ⟨x,hx,w⟩
    have q:=lo x hx;have w:=original x hx
    have t:deg r x+deg E x=deg g x:=splitD g r sub x hx
    have h:deg r x=3 ∨ deg r x=4 ∨deg r x=5 ∨deg r x=6:=by omega
    rcases h with h|h|h|h <;>simp [h,charge] <;>omega
  have eq:total V (fun x=>2*charge (deg r x))=total V (fun x=>3*deg E x):=by
    rw [scale,scale,handshake]
    change 2*Q (on r)=3*(2*delta r g)
    omega
  exact bad E size (fun x h=>(cond x h).2 (eqPoint _ _ (fun y hy=>(cond y hy).1) eq x h)) a

theorem center (g r:Graph)(ok:free g)(k:Axis)(keep:agrees g r k)(odd:oddShores r k)
    (sub:subgraph r g)(size:delta r g=4)(qg:Q (on g)=0)(qr:Q (on r)=12)
    (qf:Q (fold (on r) k)=4):
    ∃ x∈V,atV (on r) x=2 ∧ 4≤atV (fold (on r) k) x ∧ atV (fold (on r) k) x≤7 ∧
    (∀ y∈V,atV (on r) y≤6) ∧ total axes (fun i=>if i=k then 0 else 5-atV (on r) (step x i))≤4:=by
  let E:=extras r g
  let F:=fold (on r) k
  have mass:edgeCount E=4:=size
  have empty(x:Nat)(hx:x∈V):on E x k=false:=by simp [E,Budget76.extra,keep x hx]
  have orig(x:Nat)(hx:x∈V):5≤deg g x ∧ deg g x≤6:=by
    have a:=one V List.nodup_range x hx (fun y=>charge (deg g y))
    change charge (deg g x)≤Q (on g) at a
    have z:=splitCount (on g x)
    change deg g x+_=8 at z
    have p:∀d:Fin 9,charge d.val=0→5≤d.val ∧ d.val≤6:=by decide +kernel
    exact p ⟨deg g x,by omega⟩ (show charge (deg g x)=0 by omega)
  have h(x:Nat)(hx:x∈V):deg r x+deg E x=deg g x:=splitD g r sub x hx
  have both (G:Lab)(s:Bool):shoreQ G k s+shoreQ G k (!s)=Q G:=splitShore _ _ _
  have bd(s b:Bool):2*sectorQ (on r) k s b≤shoreQ (on r) k s+shoreQ F k s ∧
      shoreQ (on r) k s+shoreQ F k s≤14:=by
    have a:=bounds r k odd s b
    have c:=bounds r k odd (!s) b
    have t:=both (on r) s;have w:=both F s
    dsimp only [F] at a c w ⊢
    omega
  have rangeD(x:Nat)(hx:x∈V):2≤deg r x ∧ deg r x≤6:=by
    let s:=x.testBit k.val;let u:=label x
    have z:x∈part k s u:=by simp[part,shore,hx,s,u]
    have a:=one (part k s u) ((List.nodup_range.filter _).filter _) x z (fun x=>charge (deg r x))
    change charge (deg r x)≤sectorQ (on r) k s u at a
    have t:=bd s u;have v:=orig x hx;have w:=h x hx
    by_cases p:deg r x≤1
    · have n:deg r x=0∨deg r x=1:=by omega
      rcases n with l|l <;>simp [l,charge] at a <;>omega
    · omega
  obtain ⟨x,hx,v⟩:=extract g r ok sub size qr (fun y hy=>(rangeD y hy).1) orig FourCycle91.impossible
  have few:total V (alive E)≤5:=by
    have p(y:Nat)(hy:y∈V):2*charge (deg r y)+3*alive E y≤5*deg E y:=by
      have l:=rangeD y hy;have m:=orig y hy;have n:=h y hy
      have c:deg r y=2∨deg r y=3∨deg r y=4∨deg r y=5∨deg r y=6:=by omega
      rcases c with c|c|c|c|c <;> unfold alive <;> split <;>simp [charge,c] <;>omega
    have q:=totalLe V _ _ p
    rw [add,scale,scale,scale,handshake,mass] at q
    change 2*Q (on r)+3*total V (alive E)≤_ at q
    omega
  let s:=x.testBit k.val
  have many:4≤total (shore k s) (alive E):=by
    have a:=h x hx;have b:=orig x hx
    have t:=crowded E k empty x hx (by omega)
    unfold s;omega
  have no:shoreQ (on r) k (!s)=0:=by
    have j:=splitShore k s (alive E)
    have p(y:Nat)(hy:y∈shore k (!s)):charge (deg r y)=0:=by
      have n:=List.mem_filter.mp hy
      have b:y.testBit k.val= !s:=by simpa using n.2
      have e:deg E y=0:=by
        by_cases v:deg E y=0
        · exact v
        have t:=crowded E k empty y n.1 (by omega)
        rw [b] at t;omega
      have t:=h y n.1;have u:=orig y n.1
      have l:deg r y=5∨deg r y=6:=by omega
      rcases l with l|l <;>simp [l,charge]
    change total _ (fun y=>charge (deg r y))=0
    rw [totalCong _ _ _ p,const];omega
  have centerF:4≤atV F x ∧ atV F x≤7:=by
    have z:x∈shore k s:=by simp [shore,hx,s]
    have a:=one (shore k s) (List.nodup_range.filter _) x z (fun x=>charge (atV F x))
    change charge (atV F x)≤shoreQ F k s at a
    have b:=bd s true;have n:=both (on r) s
    have l:=splitCount (F x)
    change atV F x+_=8 at l
    have q:∀d:Fin 9,charge d.val≤2 → 4≤d.val ∧ d.val≤7:=by decide +kernel
    exact q ⟨atV F x,by omega⟩ (show charge (atV F x)≤2 by omega)
  refine ⟨x,hx,v,centerF.1,centerF.2,fun y hy=>(rangeD y hy).2,?_⟩
  let t:=fun y=>if label y=(!label x) then deg E y else 0
  have l:=gather t x hx
  have m:total V t=4:=(oneSide E (!label x)).trans mass
  have p(i:Axis):(if i=k then 0 else 5-atV (on r) (step x i))≤t (step x i):=by
    have a:=h _ (small x i hx);have b:=orig _ (small x i hx)
    simp only [t,other,if_true]
    change (if i=k then 0 else 5-deg r (step x i))≤deg E (step x i)
    split <;>omega
  exact Nat.le_trans (totalLe axes _ _ (fun i _=>p i)) (by rw [m] at l;exact l)

#print axioms center
end Find91
