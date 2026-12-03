import Half77
namespace Half77.Instance
open Core75 Fold75 Degree75 Sites75 Bound75 Repair75 Sectors76 Merit77 Budget76
open Edge76 (Key slot)
set_option maxRecDepth 5500
set_option maxHeartbeats 1100000
def cost (p:Instance)(g r:Graph)(e:Key):=if TT p.r p.k e then 2*Edge76.w (extras g r) e else 4*Edge76.w (extras g r) e
theorem cell (p:Instance)(x:Nat)(v:x∈V)(i:Axis):
    (if i≠p.k then worth (on p.g x p.k) (on p.g (step x i) p.k) (on p.g x i) else 0)+p.cost p.g p.r (slot x i)=
    (if i≠p.k then worth (on p.r x p.k) (on p.r (step x i) p.k) (on p.r x i) else 0)+p.cost p.r p.g (slot x i):=by
  simp only [cost,tt,Edge76.w,Edge76.get,Budget76.extra,p.keep x v,p.keep _ (small x i v)]
  by_cases eq:i=p.k
  · subst i;simp [p.keep x v]
  simp only [if_pos eq]
  cases on p.g x p.k <;>cases on p.g (step x i) p.k <;>cases on p.g x i <;>cases on p.r x i <;>rfl

theorem table (p:Instance):
    Merit77.score (on p.g) p.k p.s+Edge76.sum (p.cost p.g p.r)=
    Merit77.score p.E p.k p.s+Edge76.sum (p.cost p.r p.g):=by
  have sum(E:Lab)(x:Nat):total axes (fun i=>if i≠p.k then worth (E x p.k) (E (step x i) p.k) (E x i) else 0)=row E p.k x:=by
    simp [row,Field76.H,filtered]
  have D(f:Key→Nat):total V (fun x=>total axes (fun i=>f (slot x i)))=2*Edge76.sum f:=by
    rw [swapTotals,Edge76.double]
  have a:=totalCong V _ _ (fun x v=>totalCong axes _ _ (fun i _=>p.cell x v i))
  simp only [add,sum,D] at a
  have h:=both (on p.g) (same _) p.k p.s
  have j:=both (on p.r) (same _) p.k p.s
  have n:=splitShore p.k p.s (row (on p.g) p.k)
  have m:=splitShore p.k p.s (row (on p.r) p.k)
  have b:total (shore p.k (!p.s)) (row (on p.g) p.k)=total (shore p.k (!p.s)) (row (on p.r) p.k):=by
    apply totalCong;intro x hx
    obtain ⟨v,c⟩:=List.mem_filter.mp hx
    have e:x.testBit p.k.val≠p.s:=by
      intro z
      simp [z] at c
    unfold row;apply totalCong;intro i _
    rw [p.keep x v,p.keep _ (small x i v),p.far _ v e i]
  have y:joins (on p.g) p.k p.s=joins (on p.r) p.k p.s:=by
    apply totalCong; intro x hx;rw [p.keep _ (List.mem_filter.mp hx).1]
  unfold E
  omega
theorem summed (f:Key→Nat)(k:Nat):Edge76.sum (fun e=>k*f e)=k*Edge76.sum f:=by simp only [Edge76.sum,scale]
theorem edit (p:Instance):
    Merit77.score (on p.g) p.k p.s+2*p.a+2*p.W=
    Merit77.score p.E p.k p.s+4*delta p.r p.g:=by
  have e:=p.table
  have a:Edge76.sum (p.cost p.g p.r)=2*Edge76.sum (Edge76.w (extras p.g p.r))+2*Edge76.sum (uncharged p.g p.r p.k):=by
    rw [←summed,←summed,←Edge76.plus]
    apply Edge76.eq;intro t _
    cases h:TT p.r p.k t <;>simp [h,cost,uncharged,Edge76.w] <;>omega
  have b:Edge76.sum (p.cost p.r p.g)+2*Edge76.sum (yes p.r p.k (extras p.r p.g))=4*Edge76.sum (Edge76.w (extras p.r p.g)):=by
    rw [←summed,←summed,←Edge76.plus]
    apply Edge76.eq;intro t _
    cases h:TT p.r p.k t <;>simp [h,cost,yes,Edge76.w] <;>omega
  change _=2*p.a+_ at a
  change _=4*delta p.r p.g at b
  unfold W waste
  omega
#print axioms edit
end Half77.Instance
