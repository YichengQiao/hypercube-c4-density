import OneSide77
namespace Subset77
open Core75 Fold75 Bound75 Repair75 Merit77 Sectors76
def grows (g b:Graph)(k:Axis)(s:Bool):=agrees g b k ∧
    ∀ x∈shore k s,∀i,on g x i=true → on b x i=true
theorem rowBound (g b:Graph)(k:Axis)(s:Bool)(h:grows g b k s)(x:Nat)(hx:x∈shore k s):
    2*Field76.degH (on b) k x+row (on g) k x≤2*Field76.degH (on g) k x+row (on b) k x:=by
  have v: x∈V:=(List.mem_filter.mp hx).1
  have f(i:Axis)(hi:i∈Field76.H k):2*(on b x i).toNat+worth (on g x k) (on g (step x i) k) (on g x i)≤
      2*(on g x i).toNat+worth (on b x k) (on b (step x i) k) (on b x i):=by
    have p:∀u v a b:Bool,(a=true→b=true)→2*b.toNat+worth u v a≤2*a.toNat+worth u v b:=by decide +kernel
    rw [h.1 x v,h.1 _ (small x i v)]
    exact p _ _ _ _ (h.2 x hx i)
  have a:=totalLe _ _ _ f
  simp only [add,scale] at a
  exact a
theorem bound (g b:Graph)(k:Axis)(s:Bool)(h:grows g b k s):
    2*horiz (on b) k s+Merit77.score (on g) k s≤
    2*horiz (on g) k s+Merit77.score (on b) k s:=by
  have t:=totalLe (part k s false) _ _ (fun x hx=>rowBound g b k s h x (List.mem_filter.mp hx).1)
  simp only [add,scale] at t
  have j:joins (on b) k s=joins (on g) k s:=by
    apply totalCong;intro x hx
    exact congrArg Bool.toNat (h.1 _ (List.mem_filter.mp hx).1)
  unfold horiz Merit77.score
  omega
theorem strictSubgraph (g b:Graph)(k:Axis)(s:Bool)(h:grows g b k s)
    (size:horiz (on g) k s<horiz (on b) k s)(up:Merit77.score (on b) k s≤1366):
    Merit77.score (on g) k s≤1364:=by
  have f:=bound g b k s h
  omega
#print axioms strictSubgraph
end Subset77
