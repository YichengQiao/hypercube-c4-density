import Axis65
namespace Profile65
open Full62 Lift62 Parity63 Triple63 Matching64 Axis65
set_option maxHeartbeats 7000000
set_option maxRecDepth 16000
private theorem filtered (l : List α) (s : α→Bool) (f : α→Nat) :
    total (l.filter s) f=total l (fun x=>(s x).toNat*f x):=by
  induction l with
  |nil=>rfl
  |cons x l ih=>cases eq:s x <;> simp [List.filter_cons,eq,total] at ih ⊢ <;> omega
theorem twice (f : Field) :total axes (fun i=>acc (span i) f)=2*acc pairs f := by
  let w:=fun p:Pair=>atPair (f p)
  have a:=totalCong axes (fun i=>acc (span i) f)
      (fun i=>total pairs (fun p=>(p.1==i || p.2==i).toNat*w p)) (fun i _=>filtered pairs _ w)
  rw [swapTotals] at a
  have eq:=totalCong pairs (fun p=>total axes (fun i=>(p.1==i || p.2==i).toNat*w p)) (fun p=>2*w p) (by
    intro p hp
    have two (a:Pair) (mem:a∈pairs) : total axes (fun i=>(a.1==i || a.2==i).toNat)=2:=by decide +revert +kernel
    dsimp only
    calc
      total axes (fun i=>(p.1==i || p.2==i).toNat*w p)
          =total axes (fun i=>w p*(p.1==i || p.2==i).toNat):=
              totalCong axes _ _ (fun i _=>Nat.mul_comm _ _)
      _=w p*total axes (fun i=>(p.1==i || p.2==i).toNat):=scale _ _ _
      _=2*w p:=by rw [two p hp,Nat.mul_comm])
  rw [eq,scale] at a;exact a
theorem edgeSum (g : Graph) (b : Bool) : total axes (axisCount g b)=total (shore b) (deg g):=by
  unfold axisCount;rw [swapTotals];rfl
private def oddRaw (g : Graph) (b : Bool) := acc pairs (odd g b)
private theorem rootBudget (g : Graph) (b : Bool) (six : SixBound g b) (ds : Degrees g b)
    (h5 : hist g b 5=91) (h6 : hist g b 6=34) (h8 : hist g b 8=3) (xs : List Nat) (rs : roots g b=xs) :
    acc pairs (debit g b)+3*scoreRoots xs pairs=216 :=by
  have sum:=totalDebit g b six ds h5 h6 h8
  change acc pairs (debit g b)+3*acc pairs (odd g b)=216 at sum
  rwa [computeRoots,rs] at sum
private theorem rootAxis (g : Graph) (b : Bool) (six : SixBound g b) (ds : Degrees g b)
    (h5 : hist g b 5=91) (h6 : hist g b 6=34) (h8 : hist g b 8=3) (xs : List Nat) (rs : roots g b=xs) (i : Axis) :
    48*axisCount g b i=3789+30*absent g b i+3*scoreRoots xs (span i)+acc (span i) (debit g b) :=by
  have e:=directional g b six ds h5 h6 h8 i
  rwa [computeRoots,rs] at e
/-- No 85-edge direction in the two small column classes of canonical 466. -/
theorem fourDifferent (g : Graph) (b : Bool) (six : SixBound g b) (ds : Degrees g b)
    (h5 : hist g b 5=91) (h6 : hist g b 6=34) (h8 : hist g b 8=3) (rs : roots g b=[0,15,243]) (i : Axis) (hi:i.val<4) :
    axisCount g b i≠85 :=by
  have z:=rootBudget g b six ds h5 h6 h8 _ rs
  have k:=rootAxis g b six ds h5 h6 h8 _ rs i
  have ub:=subsetDebit g b i
  have oddN:scoreRoots [0,15,243] pairs=68:=by decide +kernel
  have val (i : Axis) (h:i.val<4): scoreRoots [0,15,243] (span i)=19:=by decide +revert +kernel
  rw [oddN] at z;rw [val i hi] at k
  omega
/-- An actual subgraph with the ordinary distribution and 466 roots has a direction of at most 84 edges. -/
theorem small466 (g : Graph) (b : Bool) (e : total (shore b) (deg g)=683) (six : SixBound g b) (ds : Degrees g b)
    (h5 : hist g b 5=91) (h6 : hist g b 6=34) (h8 : hist g b 8=3) (rs : roots g b=[0,15,243]) :
    ∃ i:Axis,axisCount g b i≤84 :=by
  apply Classical.byContradiction
  intro h
  simp only [not_exists,Nat.not_le] at h
  let floor (i : Axis):=if i.val<4 then 86 else 85
  have t:=totalLe axes floor (axisCount g b) (by
    intro i _;have hi:=h i;by_cases y:i.val<4
    · have ex:=fourDifferent g b six ds h5 h6 h8 rs i y
      simp [floor,y];omega
    · simp [floor,y];omega)
  have n: total axes floor=684:=by decide +kernel
  rw [edgeSum,e,n] at t;omega

/-- Distribution C is impossible at canonical distance 448. -/
theorem noC448 (g : Graph) (b : Bool) (e : total (shore b) (deg g)=683) (six : SixBound g b) (ds : Degrees g b)
    (h5 : hist g b 5=91) (h6 : hist g b 6=34) (h8 : hist g b 8=3) (rs : roots g b=[0,15,240])
    (C : ∀i:Axis,axisCount g b i=85 ∨ axisCount g b i=86):False:=by
  have z:=rootBudget g b six ds h5 h6 h8 _ rs
  have oddN:scoreRoots [0,15,240] pairs=60:=by decide +kernel
  rw [oddN] at z
  have le:=totalLe axes (fun i=>18*axisCount g b i)
      (fun i=>1524+acc (span i) (debit g b)) (by
    intro i _
    have k:=rootAxis g b six ds h5 h6 h8 _ rs i
    have val (i : Axis):scoreRoots [0,15,240] (span i)=15:=by decide +revert +kernel
    rw [val] at k
    rcases C i with ci|ci <;> dsimp only <;> omega)
  rw [add,scale,const,axesLen,twice,edgeSum,e] at le;omega

/-- At canonical 446 the unique common support of the two size-four vectors must have 86 edges in C. -/
theorem pinnedC446 (g : Graph) (b : Bool) (e : total (shore b) (deg g)=683) (six : SixBound g b) (ds : Degrees g b)
    (h5 : hist g b 5=91) (h6 : hist g b 6=34) (h8 : hist g b 8=3) (rs : roots g b=[0,15,113])
    (C : ∀i:Axis,axisCount g b i=85 ∨ axisCount g b i=86):axisCount g b 0=86:=by
  have z:=rootBudget g b six ds h5 h6 h8 _ rs
  have np:scoreRoots [0,15,113] pairs=58:=by decide +kernel
  rw [np] at z
  rcases C 0 with h0|h0
  · exfalso
    let base (i:Axis):=if i.val=0 then 4 else if i.val=7 then 0 else 1
    have le:=totalLe axes (fun i=>18*axisCount g b i+6*base i)
        (fun i=>1530+acc (span i) (debit g b)) (by
      intro i _;have k:=rootAxis g b six ds h5 h6 h8 _ rs i
      have val (j : Axis) :scoreRoots [0,15,113] (span j)=if j.val=0 then 19 else if j.val=7 then 7 else 15:=by decide +revert +kernel
      rw [val] at k
      by_cases a:i.val=0
      · have eq:i=0:=Fin.ext a
        subst i;change 48*axisCount g b 0=3789+30*absent g b 0+3*19+_ at k
        dsimp only;change 18*axisCount g b 0+6*4≤_;omega
      · by_cases j:i.val=7
        · simp [a,j,base] at k ⊢
          rcases C i with ci|ci <;> omega
        · simp only [a,j,if_false,base] at k ⊢
          rcases C i with ci|ci <;> omega)
    have baseN:total axes base=10:=by decide +kernel
    rw [add,scale,scale,add,const,axesLen,edgeSum,e,baseN,twice] at le;omega
  · exact h0
#print axioms fourDifferent
#print axioms small466
#print axioms noC448
#print axioms pinnedC446
end Profile65
