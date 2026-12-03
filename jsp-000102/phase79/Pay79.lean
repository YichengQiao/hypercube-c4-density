import Slice79
import Large79
namespace Pay79
open Core75 Boundary78 Shared78 Large79 Orbit78 Slice79
set_option maxRecDepth 6800
set_option maxHeartbeats 1000000
structure Cover (l:List Axis)(w:Ledger)(f:Mark)(a:Axis):Prop where
  cross:∀x∈V,∀d∈l,(slope f x d).toNat≤w d x
  along:∀x∈V,(slope f x a).toNat≤w a x
def across (l:List Axis)(f:Mark)(a:Axis)(x:Nat):=walk l (fun y=>(slope f y a).toNat) x
theorem gap (l:List Axis)(f:Mark)(a:Axis)(x:Nat):
    (ct l f x-ct l f (step x a))+(ct l f (step x a)-ct l f x)≤across l f a x:=by
  have u:=Boundary78.gap l f a x
  have v:=Boundary78.gap l f a (step x a)
  rw [twice,symmetric] at v
  unfold across;omega
theorem far (l:List Axis)(len:l.length=5)(w:Ledger)(f:Mark)(a:Axis)
    (c:Cover l w f a)(x:Nat)(hx:x∈V):
    2*minor l f x≤heat l w (step x a)+2*across l f a x:=by
  have t:=lower l f (by omega) (step x a)
  have b:=belowHeat _ _ _ c.cross _ (small x a hx)
  have p:=size l f (step x a)
  have q:=size l f x
  rw [len] at t p q
  have v:absSize 32 (ct l f (step x a))≤Price78.p 5 (ct l f (step x a)):=(prices _ p).1
  have h:=gap l f a x
  unfold minor absSize at *
  omega
theorem line (l:List Axis)(w:Ledger)(f:Mark)(a:Axis)(c:Cover l w f a)(x:Nat)(hx:x∈V):
    2*across l f a x≤walk (a::l) (w a) x:=by
  have b:=belowLine l _ _ _ c.along x hx
  have d:=belowLine l _ _ _ c.along _ (small x a hx)
  rw [symmetric] at d
  rw [walk];unfold across;omega
theorem twoLine (l:List Axis)(w:Ledger)(f:Mark)(k a:Axis)
    (c:Cover l w f a)(x:Nat)(hx:x∈V)(nd:(k::a::l).Nodup):
    2*(across l f a x+across l f a (step x k))≤bill w a:=by
  have b:=line _ _ _ _ c x hx
  have d:=line _ _ _ _ c _ (small x k hx)
  have q:=limited _ nd x hx (w a)
  rw [walk] at q
  unfold bill;omega
theorem bad (l:List Axis)(len:l.length=5)(f:Mark)(k:Axis)(x:Nat)
    (hb:bd (k::l) f x<4*min (ct (k::l) f x) (64-ct (k::l) f x)):
    let a:=ct l f x;let b:=ct l f (step x k)
    price a+price b+(a-b)+(b-a)<2*absSize 64 (a+b):=by
  have eq:rate (k::l) f=(fun y=>(slope f y k).toNat+rate l f y):=rfl
  have b:bd (k::l) f x=bd l f x+bd l f (step x k)+2*across l f k x:=by
    unfold bd across;rw [walk,eq,mix,mix,symmetric];omega
  have q:=gap l f k x
  have d:=lower l f (by omega) x
  have e:=lower l f (by omega) (step x k)
  rw [len] at d e
  rw [b,show ct (k::l) f x=ct l f x+ct l f (step x k) from rfl] at hb
  dsimp only;unfold price absSize;omega
theorem region (l:List Axis)(len:l.length=5)(w:Ledger)(i j k:Axis)
    (nd:(k::i::j::l).Nodup)
    (f g h:Mark)(fc:Cover l w f k)(gc:Cover l w g j)(hc:Cover l w h i)
    (tri:∀x∈V,minor l f x≤minor l g x+minor l h x)
    (lim:total V (T l w)+bill w i+bill w j+bill w k<128)
    (x:Nat)(hx:x∈V)(hb:bd (k::l) f x<4*min (ct (k::l) f x) (64-ct (k::l) f x)):
    128≤total V (T l w)+2*bill w k:=by
  have ij:(k::i::l).Nodup:=by simp only [List.nodup_cons,List.mem_cons,not_or] at nd ⊢;simp_all
  have ji:(k::j::l).Nodup:=by simp only [List.nodup_cons,List.mem_cons,not_or] at nd ⊢;simp_all
  have kk:(k::l).Nodup:=by simp only [List.nodup_cons,List.mem_cons,not_or] at nd ⊢;simp_all
  have row(y:Nat)(hy:y∈V):
      2*price (ct l f y)≤heat l w y ∧
      2*(price (ct l f y)+minor l f y)≤
        walk (i::j::l) (T l w) y+2*(across l g j y+across l h i y):=by
    have a:=far l len w g j gc y hy
    have b:=far l len w h i hc y hy
    have c:=tri y hy
    have e:=belowHeat _ _ _ fc.cross y hy
    have v:=lower l f (by omega) y
    rw [len] at v
    change _ ∧ _≤heat l w y+heat l w (step y j)+
      (heat l w (step y i)+heat l w (step (step y i) j))+_
    unfold price;omega
  obtain ⟨q,r⟩:=row x hx
  obtain ⟨u,v⟩:=row _ (small x k hx)
  have a:=twoLine _ _ _ _ _ gc x hx ji
  have b:=twoLine _ _ _ _ _ hc x hx ij
  have c:=line _ _ _ _ fc x hx
  have e:walk (k::l) (w k) x≤bill w k:=limited _ kk x hx _
  have bound:=limited _ nd x hx (T l w)
  have bound2:=limited _ kk x hx (T l w)
  rw [walk] at bound
  change heat l w x+heat l w (step x k)≤_ at bound2
  have n:=size l f x;have m:=size l f (step x k)
  rw [len] at n m
  have d:=gap l f k x
  have bad0:=bad l len f k x hb
  unfold minor at r v
  have s:=chamber _ _ n m bad0 (by omega)
  omega
#print axioms region
end Pay79
