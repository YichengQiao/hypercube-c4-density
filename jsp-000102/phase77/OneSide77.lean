import Edit77
namespace Half77.Instance
open Core75 Fold75 Degree75 Sites75 Bound75 Repair75 Sectors76 Merit77 Budget76
open Edge76 (Key slot)
set_option maxRecDepth 5000
set_option maxHeartbeats 900000
theorem rate (p:Instance):
    6*Merit77.score (on p.g) p.k p.s+12*p.a+12*p.W+7*shoreQ p.E p.k p.s+shoreQ p.F p.k p.s=8192+24*delta p.r p.g:=by
  have e:=p.edit
  have j:=Peak77.oddScore p.E (same _) p.k p.s p.odd
  unfold F
  omega
theorem penalty (p:Instance)(c:p.cut x i):p.mark x i≤p.W:=by
  let u:=yes p.r p.k (extras p.r p.g)
  have v:=Edge76.le (Edge76.single (slot x i) (u (slot x i))) u (by
    intro e _;by_cases h:e=slot x i <;>simp [Edge76.single,h])
  rw [Edge76.singles _ (Edge76.good _ _ c.1)] at v
  unfold u at v
  rw [p.debit c] at v
  unfold W waste;omega
theorem short (p:Instance)(r:delta p.r p.g≤1):
    Merit77.score (on p.g) p.k p.s≤1365:=by
  have e:=p.rate
  by_cases z:delta p.r p.g=0
  · omega
  obtain ⟨x,v,i,h,f,g⟩:=source _ _ _ p.keep (by omega)
  have c:p.cut x i:=⟨v,h,f,g⟩
  have a:charge (atV p.E x)+charge (atV p.E (step x i))≤shoreQ p.E p.k p.s:=
    pair _ (List.filter_sublist.nodup List.nodup_range) x (step x i) (p.near c)
       (p.near (p.reverse c)) (stepNe x i) (fun x=>charge (atV p.E x))
  have b:=p.sumDeg c
  have t:5≤atV p.E x+charge (atV p.E x):=(Charges76.num p.E x).1
  have l:5≤atV p.E (step x i)+charge (atV p.E (step x i)):=(Charges76.num p.E (step x i)).1
  have h: p.arms x i≤p.a:=(p.pays c).1
  have j:=p.crossMark x i
  have w:=p.penalty c
  omega
#print axioms rate
#print axioms short
end Half77.Instance

namespace OneSide77
open Core75 Fold75 Bound75 Repair75
theorem peak (g:Graph)(sq:free g)(large:683≤edgeCount g)(k:Axis):
    ∃ s,1366≤Merit77.score (on g) k s ∧ ∀r, agrees g r k →
      Peak77.oddSide (on r) k s →
      (∀ x∈V,x.testBit k.val≠s → ∀i,on g x i=on r x i) →
      2≤delta r g:=by
  obtain ⟨s,h⟩:=Merit77.necessary g sq large k
  refine ⟨s,h,?_⟩
  intro r keep odd far
  by_cases e:delta r g≤1
  · have b:Merit77.score (on g) k s≤1365:=
      Half77.Instance.short ⟨g,r,k,sq,s,keep,odd,far⟩ e
    omega
  omega
#print axioms peak
end OneSide77
