import Empty79
namespace Sum79
open Core75 Bound75 Shared78 Empty79 Columns79
open PairBase78 (col)
set_option maxHeartbeats 900000
set_option maxRecDepth 5000
def oneEven (g:Graph)(h:Axis):=col g h%2=0 ∧ ∀a,a≠h→col g a%2=1
theorem outside4 (i j k h:Axis):∃a:Axis,a≠i∧a≠j∧a≠k∧a≠h:=by
  apply Classical.byContradiction
  intro fail
  let u:=fun i a:Axis=>if a=i then 1 else 0
  have e(a:Axis):1≤u i a+u j a+u k a+u h a:=by
    by_cases x:a=i
    · unfold u;rw [if_pos x];omega
    by_cases y:a=j
    · unfold u;rw [if_pos y];omega
    by_cases z:a=k
    · unfold u;rw [if_pos z];omega
    by_cases w:a=h
    · unfold u;rw [if_pos w];omega
    exact (fail ⟨a,x,y,z,w⟩).elim
  have v(a:Axis):total axes (u a)=1:=by unfold u;rw [pick _ Sites75.nodup,if_pos (Sites75.member a)]
  have b:=totalLe axes _ _ (fun a _=>e a)
  rw [const,add,add,add,v,v,v,v]at b
  change 8≤4 at b
  omega
theorem mix (g:Graph)(R:Axis→Graph)(q:repairs g R)(prior:low g)(ext:excluded g R)
    (h:Axis)(prof:oneEven g h)(i j k:Axis)(ij:i≠j)(ik:i≠k)(jk:j≠k)(tie:ties g R i j k):
    (i=h ∨ j=h ∨ k=h) ∧ (11≤d g R i ∨ 11≤d g R j ∨ 11≤d g R k):=by
  obtain ⟨H,m⟩:=support _ _ q prior ext _ _ _ ij ik jk tie
  obtain ⟨a,ai,aj,ak,ah⟩:=outside4 i j k h
  have z:=parity g H a
  rw [m.out _ ai aj ak,Nat.zero_add,prof.2 _ ah]at z
  have key(b:Axis):col H b%2=1:=(allParity H m.odd b a).trans z.symm
  constructor
  · by_cases f:i=h
    · exact .inl f
    by_cases s:j=h
    · exact .inr (.inl s)
    by_cases t:k=h
    · exact .inr (.inr t)
    have b:=parity g H h
    rw [m.out h (Ne.symm f) (Ne.symm s) (Ne.symm t),Nat.zero_add,prof.1,key]at b
    omega
  have v(b:Axis)(ne:b≠h):colCost g H b%2=0:=by
    have e:=parity g H b
    have o:=prof.2 _ ne
    rw [key]at e;omega
  unfold ties at tie
  have e:=m.ci;have f:=m.cj
  by_cases y:i=h
  · have u:=v j (by rw [←y];exact Ne.symm ij)
    omega
  have u:=v i y
  omega
theorem collect (i j k:Axis)(ij:i≠j)(ik:i≠k)(jk:j≠k)(w:Axis→Nat)(n:Nat)
    (rest:∀a,a≠i→a≠j→a≠k→n≤w a):
    w i+w j+w k+5*n≤total axes w:=by
  let l:=Pivot79.outside i j k
  have p:(i::j::k::l).Perm axes:=(Large79.splitAxes _ _ _ ij ik jk).2.2.2
  have e:=p.length_eq
  change l.length+1+1+1=8 at e
  have u:=totalLe l (fun _=>n) w (by
    intro a m
    have b:a≠i∧a≠j∧a≠k:=by simpa [l,Pivot79.outside,Sites75.member] using m
    exact rest a b.1 b.2.1 b.2.2)
  rw [const,show l.length=5 by omega]at u
  rw [←Large79.reordering p w]
  change _ ≤ w i+(w j+(w k+total l w));omega
theorem thirty (g:Graph)(R:Axis→Graph)(q:repairs g R)(prior:low g)
    (i j k:Axis)(ij:i≠j)(ik:i≠k)(jk:j≠k):30≤d g R i+d g R j+d g R k:=
  Threshold79.thirty i j k ij ik jk _ _ _ _ (q i).2 (q j).2 (q k).2 prior
theorem anyTie (g:Graph)(R:Axis→Graph)(q:repairs g R)(prior:low g)(ext:excluded g R)
    (i j k:Axis)(ij:i≠j)(ik:i≠k)(jk:j≠k)(tie:ties g R i j k)(n:Nat)(n0:n≤14)
    (big:n≤d g R i ∨ n≤d g R j ∨ n≤d g R k):
    30+5*(n+1)≤total axes (d g R):=by
  have aux(i j k:Axis)(ij:i≠j)(ik:i≠k)(jk:j≠k)(tie:ties g R i j k)(cap:n≤d g R k):
      30+5*(n+1)≤total axes (d g R):=by
    have b:=collect i j k ij ik jk (d g R) (n+1) (by
      intro a ai aj ak
      have t:=thirty g R q prior _ _ _ ij (Ne.symm ai) (Ne.symm aj)
      by_cases y:ties g R i j a
      · have v:=overlap _ _ q prior ext _ _ _ _ ij ik jk (Ne.symm ai) (Ne.symm aj) (Ne.symm ak) tie y
        omega
      unfold ties at y tie
      omega)
    unfold ties at tie;omega
  rcases big with m|m|m
  · exact aux j k i jk (Ne.symm ij) (Ne.symm ik) (by unfold ties at *;omega) m
  · exact aux i k j ik ij (Ne.symm jk) (by unfold ties at *;omega) m
  exact aux i j k ij ik jk tie m
theorem ninety (g:Graph)(R:Axis→Graph)(q:repairs g R)(prior:low g)(ext:excluded g R)
    (h:Axis)(prof:oneEven g h)(i j k:Axis)(ij:i≠j)(ik:i≠k)(jk:j≠k)(tie:ties g R i j k):
    90≤total axes (d g R):=
  anyTie _ _ q prior ext _ _ _ ij ik jk tie 11 (by decide) (mix _ _ q prior ext _ prof _ _ _ ij ik jk tie).2
#print axioms ninety
end Sum79
