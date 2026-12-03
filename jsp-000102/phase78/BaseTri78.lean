import Refine78
namespace BaseTri78
open Core75 Fold75 Repair75 Shared78 Bound75
set_option maxHeartbeats 800000
set_option maxRecDepth 3900
def single (E:Lab)(a:Axis):=total (Edge76.lower a) fun x=>(E x a).toNat
def extra (i j k:Axis):=(common i j).filter (fun a=>a≠k)
def outside (i j k:Axis)(g r:Graph):=
  distance g r-single (diff g r) i-single (diff g r) j-single (diff g r) k
theorem parts (i j:Axis)(ne:i≠j)(g r:Graph):
    part (common i j) (diff g r)+single (diff g r) i+single (diff g r) j=distance g r:=by
  rw [←distEq];exact Common78.split i j ne _
theorem split (i j k:Axis)(ki:k≠i)(kj:k≠j)(E:Lab):
    part (extra i j k) E+single E k=part (common i j) E:=by
  let l:=common i j
  have nd:l.Nodup:=List.filter_sublist.nodup Sites75.nodup
  have t:k∈l:=(memCommon _ _ _).mpr ⟨ki,kj⟩
  have s:total l (fun i=>if i=k then single E i else 0)=single E k:=by rw [pick _ nd,if_pos t]
  rw [←s]
  unfold part extra
  rw [filtered,←add]
  apply totalCong; intro a _;by_cases e:a=k <;>simp [single,e]
theorem extraPart (i j k:Axis)(ne:i≠j)(ki:k≠i)(kj:k≠j)(g r:Graph):
    part (extra i j k) (diff g r)=outside i j k g r:=by
  have a:=split i j k ki kj (diff g r)
  have b:=parts i j ne g r
  unfold outside;omega
theorem restore (i j k:Axis)(ne:i≠j)(ki:k≠i)(kj:k≠j)(g r:Graph):
    outside i j k g r+single (diff g r) k+single (diff g r) i+single (diff g r) j=distance g r:=by
  rw [←extraPart i j k ne ki kj,split i j k ki kj,parts i j ne]
theorem kept (g r:Graph)(i:Axis)(keep:agrees g r i):single (diff g r) i=0:=by
  unfold single
  have z(x:Nat)(h:x∈Edge76.lower i):(diff g r x i).toNat=0:=by
    simp [diff,keep x (List.mem_filter.mp h).1]
  rw [totalCong _ _ _ z,const,Nat.mul_zero]

def require (u:Nat):=max (Refine78.p u) (15+Refine78.p u/2-u)
structure Link (i j k:Axis)(g r s:Graph)(u:Nat):Prop where
  small:u≤8
  high:require u≤distance g r+distance g s
  left:15≤distance g s+single (diff g r) j+u
  right:15≤distance g r+single (diff g s) i+u
  spread:Refine78.p u≤outside i j k g r+outside i j k g s+u

theorem link (i j k:Axis)(ne:i≠j)(ki:k≠i)(kj:k≠j)(g r s:Graph)
    (sq:free g)(big:683≤edgeCount g)(prior:∀h,allOdd h→15≤distance g h)
    (u:oddShores r i)(v:oddShores s j)(keep:agrees g r i)(keep':agrees g s j)
    (cap:distance g r+distance g s≤26):∃l, Link i j k g r s l:=by
  let C:=common i j
  have t:=triangle r s g C
  have a:=parts i j ne g r
  have b:=parts i j ne g s
  rw [kept _ _ _ keep] at a
  rw [kept _ _ _ keep'] at b
  unfold C at t
  obtain ⟨w,hw⟩:=discrepancy _ _ _ _ u v
  have c:=eqC _ _ _ _ hw
  obtain ⟨f,hf,size,bd,lo⟩:=Refine78.select i j ne w (by omega)
  rw [←c] at bd lo
  have pot:potential i j (diff r s) f:=fun x hx d hd=>(hw _ hx _ hd).trans (hf _ hx _ hd)
  have rev:potential j i (diff s r) f:=by
    intro x hx d hd
    rw [commC] at hd
    simpa only [diff,Bool.xor_comm] using pot x hx d hd
  have e(x y:Axis)(st:x≠y)(R S:Graph)(o:oddShores R x)(q:oddShores S y)
      (p:potential x y (diff R S) f):
      15+part (common x y) (diff g R)≤distance g R+distance g S+volume f:=by
    have d:=cost g R S x y f
    have h:=shores R S x y f p o q
    rcases uniform _ _ _ st h.1 h.2 with ok|no
    · have l:=prior _ ok;omega
    by_cases short:distance g (stitch R S y f)≤26
    · exact (Twin78.excludeEven g _ x y st sq big h.1 short no).elim
    omega
  have l:=e i j ne r s u v pot
  have m:=e j i (Ne.symm ne) s r v u rev
  rw [commC]at m
  have cut:single (diff r s) k≤volume f:=by
    have eq:single (diff r s) k=single (slope f) k:=by
      apply totalCong;intro x hx
      rw [pot _ (List.mem_filter.mp hx).1 _ ((memCommon _ _ _).mpr ⟨ki,kj⟩)]
    rw [eq];exact slopeLe _ _
  have h:=triangle r s g (extra i j k)
  rw [extraPart i j k ne ki kj g r,extraPart i j k ne ki kj g s]at h
  have splitC:=split i j k ki kj (diff r s)
  refine ⟨volume f,size,?_,by omega,by omega,by omega⟩
  unfold require
  omega
#print axioms link
end BaseTri78
