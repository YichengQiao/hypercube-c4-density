import Profile65
namespace Transport65
open Full62 Lift62 Parity63 Triple63 Matching64 Axis65 Profile65
set_option maxHeartbeats 8000000
set_option maxRecDepth 16000
private theorem pairGeom (x y z : Nat) (p : Pair) :
  atPair (fun a b=>(hit p a b x+hit p a b y+hit p a b z)%2) =
  1+2*distinctTypes (classes x y z p.1) (classes x y z p.2) := by
  unfold atPair hit classes
  cases x.testBit p.1.val <;> cases x.testBit p.2.val <;> cases y.testBit p.1.val <;>
    cases y.testBit p.2.val <;> cases z.testBit p.1.val <;> cases z.testBit p.2.val <;> decide


private theorem distances (x y z : Nat) :
    distance x y=typeCount x y z 1+typeCount x y z 2 ∧
    distance x z=typeCount x y z 1+typeCount x y z 3 ∧
    distance y z=typeCount x y z 2+typeCount x y z 3 := by
  dsimp only [typeCount,distance]
  repeat rw [←add]
  exact ⟨totalCong _ _ _ (by intro i _;unfold atom classes;cases x.testBit i.val <;> cases y.testBit i.val <;> cases z.testBit i.val <;> decide),
    totalCong _ _ _ (by intro i _;unfold atom classes;cases x.testBit i.val <;> cases y.testBit i.val <;> cases z.testBit i.val <;> decide),
    totalCong _ _ _ (by intro i _;unfold atom classes;cases x.testBit i.val <;> cases y.testBit i.val <;> cases z.testBit i.val <;> decide)⟩


private theorem rootLen (l : List Nat) (g : Graph) :
    total l (h g)=(l.filter (complete g)).length:=by
  induction l with
  |nil=>rfl
  |cons x l ih=>cases hv:complete g x <;> simp [List.filter_cons,hv,h,total] at ih ⊢ <;>omega
private theorem allZero (l : List α) (f : α→Nat) (z:total l f=0) (x : α) (hx:x∈l) : f x=0:=by
  induction l with
  |nil=>simp at hx
  |cons y l ih=>
    change f y+total l f=0 at z
    rcases List.mem_cons.mp hx with eq|mem
    · rw [eq];omega
    · exact ih (by omega) mem
private def ind (g : Graph) (x j : Nat) :=(decide (deg g x=j)).toNat
/-- The ordinary histogram follows from the true 683-edge count, physical square-freeness,
the upstream one-shore six-face bound, and three full roots having some distance other than four. -/
theorem actualHistogram (g : Graph) (b : Bool) (e:total (shore b) (deg g)=683)
    (sq:free g) (six:SixBound g b) (x y z : Nat) (roots3:roots g b=[x,y,z])
    (no444:¬(distance x y=4 ∧ distance x z=4 ∧ distance y z=4)) :
    Degrees g b ∧ hist g b 5=91 ∧ hist g b 6=34 ∧ hist g b 8=3 :=by
  have q:=physicalThree g sq b e six x y z roots3
  have f0:total (shore b) (four g)=0:=by
    by_cases p:0<total (shore b) (four g)
    · exact False.elim (no444 (q.2.2 p))
    · omega
  have ds : Degrees g b:=by
    intro v hv
    have ex:=allZero _ _ q.1 v hv
    have fo:=allZero _ _ f0 v hv
    have upper:=totalLe axes (fun i=>(on g v i).toNat) (fun _=>1) (fun _ _=>Bool.toNat_le _)
    rw [const,axesLen] at upper
    change deg g v≤8 at upper
    by_cases p:deg g v=4
    · simp [four,p] at fo
    by_cases p':deg g v≤3 ∨ deg g v=7
    · simp [exceptional,p'] at ex
    omega
  have fullEq: hist g b 8=fullCount g b:=by
    apply totalCong;intro v _
    cases c:complete g v with
    |true=>simp [h,c,fullDeg g v c]
    |false=>have ne:deg g v≠8:=by intro eight;have other:complete g v=true:=(full_iff_degree_eight g v).mpr eight;simp_all
            simp [h,c,ne]
  have rN:fullCount g b=3:=by
    unfold fullCount;rw [rootLen];change (roots g b).length=3;rw [roots3];rfl
  have n8:=fullEq.trans rN
  have a:=totalCong (shore b) (fun _=>1) (fun v=>ind g v 5+ind g v 6+ind g v 8)
      (fun v hv=>by rcases ds v hv with h|h|h <;>simp [ind,h])
  have bnd:=totalCong (shore b) (deg g)
      (fun v=>5*ind g v 5+6*ind g v 6+8*ind g v 8)
      (fun v hv=>by rcases ds v hv with h|h|h <;>simp [ind,h])
  rw [const,add,add] at a
  rw [e,add,add,scale,scale,scale] at bnd
  have size (s:Bool):(shore s).length=128:=by decide +revert +kernel
  rw [size] at a
  change 128*1=hist g b 5+hist g b 6+hist g b 8 at a
  change 683=5*hist g b 5+6*hist g b 6+8*hist g b 8 at bnd
  exact ⟨ds,by omega,by omega,n8⟩
private def other (i : Axis) (p : Pair) :=if p.1=i then p.2 else p.1
private theorem sumsPerm (l r : List Nat) (p:l.Perm r) : l.sum=r.sum:=by
  induction p with
  |nil=>rfl
  |cons x _ ih=>simp [ih]
  |swap x y l=>simp only [List.sum_cons];omega
  |trans _ _ a b=>exact a.trans b
private theorem filterE (l : List α) (k:α→Bool) (f:α→Nat) :
    total (l.filter k) f=total l (fun x=>if k x then f x else 0):=by
  induction l with
  |nil=>rfl
  |cons x l ih=>cases b:k x <;>simp [List.filter_cons,b,total] at ih ⊢ <;>omega
def different (x y z : Nat) (i : Axis) :=total axes (fun j=>distinctTypes (classes x y z i) (classes x y z j))
theorem oddAxis (x y z : Nat) (i:Axis) :
    scoreRoots [x,y,z] (span i)=7+2*different x y z i:=by
  let t:=classes x y z
  let f (j:Axis):=distinctTypes (t i) (t j)
  have per (a : Axis) : ((span a).map (other a)).Perm (axes.filter (fun j=>j != a)):=by decide +revert +kernel
  have length (a:Axis):(span a).length=7:=by decide +revert +kernel
  have v:=totalCong (span i)
    (fun p=>atPair (fun a b=>total [x,y,z] (hit p a b)%2))
    (fun p=>1+2*f (other i p)) (by
      intro p hp;dsimp only
      have pred:= (List.mem_filter.mp hp).2
      have eq:p.1=i ∨ p.2=i:=by simpa using pred
      have hsum (a b:Bool):total [x,y,z] (hit p a b)=hit p a b x+hit p a b y+hit p a b z:=by simp [total];omega
      simp only [hsum,pairGeom]
      rcases eq with a|b
      · simp [other,a,f,t]
      · by_cases a:p.1=i
        · simp [other,a,f,t]
        · simp only [other,a,if_false,f,t,b]
          unfold distinctTypes
          by_cases ne:classes x y z p.1=classes x y z i <;> simp_all [and_comm,and_left_comm,ne_comm])
  change scoreRoots [x,y,z] (span i)=_ at v
  rw [add,const,length,scale] at v
  have trans:=sumsPerm _ _ ((per i).map f)
  change ((List.map f ((span i).map (other i))).sum)=_ at trans
  simp only [List.map_map,Function.comp_def] at trans
  change total (span i) (fun p=>f (other i p))=total (axes.filter (fun j=>j != i)) f at trans
  rw [filterE] at trans
  have own:f i=0:=by simp [f,distinctTypes]
  have ff:=totalCong axes (fun j=>if j != i then f j else 0) f (by intro j _;by_cases eq:j=i <;>simp [eq,own])
  rw [ff] at trans;change _=different x y z i at trans;omega

private theorem classCases (x y z : Nat) (i : Axis) : classes x y z i=0 ∨ classes x y z i=1 ∨ classes x y z i=2 ∨ classes x y z i=3:=by
  dsimp [classes,classBit];cases x.testBit i.val <;> cases y.testBit i.val <;> cases z.testBit i.val <;>decide
private theorem crossCounts (x y z : Nat) (i : Axis) :
    (classes x y z i=1 → different x y z i=typeCount x y z 2+typeCount x y z 3) ∧
    (classes x y z i=2 → different x y z i=typeCount x y z 1+typeCount x y z 3) :=by
  constructor <;> intro role <;> unfold different typeCount <;> rw [←add] <;> apply totalCong <;> intro j hj <;>
    rcases classCases x y z j with l|l|l|l <;> simp [atom,distinctTypes,role,l]
/-- Arbitrary physical labels. The first pair is the unique pair at distance four.
The parity side is arbitrary and the other side is unrestricted. -/
theorem noHigh466 (g : Graph) (b : Bool) (e:total (shore b) (deg g)=683) (sq:free g)
    (six:SixBound g b) (x y z:Nat) (roots3:roots g b=[x,y,z])
    (xy:distance x y=4) (xz:distance x z=6) (yz:distance y z=6) :
    ∃ i : Axis,axisCount g b i≤84:=by
  obtain ⟨ds,h5,h6,h8⟩:=actualHistogram g b e sq six x y z roots3 (by omega)
  have ds3:=distances x y z
  have abc (a b c : Nat) (ab:a+b=4) (ac:a+c=6) (bc:b+c=6):a=2 ∧ b=2 ∧ c=4:=by omega
  obtain ⟨a,a',c⟩:=abc _ _ _ (ds3.1.symm.trans xy) (ds3.2.1.symm.trans xz) (ds3.2.2.symm.trans yz)
  have oo:=oddFormula g b x y z roots3
  simp only [a,a',c] at oo
  have ztotal:=totalDebit g b six ds h5 h6 h8
  rw [oo] at ztotal
  apply Classical.byContradiction
  intro n; simp only [not_exists,Nat.not_le] at n
  have bound:=totalLe axes (fun i=>85+atom 1 (classes x y z) i+atom 2 (classes x y z) i) (axisCount g b) (by
    intro i _
    have k:=directional g b six ds h5 h6 h8 i
    rw [computeRoots,roots3,oddAxis] at k
    have ub:=subsetDebit g b i
    have cit:=crossCounts x y z i
    have hi:=n i
    rcases classCases x y z i with l|l|l|l
    · simp [atom,l];omega
    · have sig:=cit.1 l;simp only [a',c] at sig
      rw [sig] at k;simp [atom,l];omega
    · have sig:=cit.2 l;simp only [a,c] at sig
      rw [sig] at k;simp [atom,l];omega
    · simp [atom,l];omega)
  rw [add,add,const,axesLen,edgeSum,e] at bound
  change 8*85+typeCount x y z 1+typeCount x y z 2≤683 at bound;omega
private theorem pairProd (f g : Axis→Nat) :
    total axes (fun i=>f i*g i)+total pairs (cross f g)=total axes f * total axes g := by
  have sym : total axes (fun i=>total axes (fun j=>f i*g j)) =
      total axes (fun i=>f i*g i)+total pairs (cross f g) := by
    have ax : axes=[0,1,2,3,4,5,6,7] := by decide
    have ps : pairs=[(0,1),(0,2),(0,3),(0,4),(0,5),(0,6),(0,7),(1,2),(1,3),(1,4),(1,5),(1,6),(1,7),(2,3),(2,4),(2,5),(2,6),(2,7),(3,4),(3,5),(3,6),(3,7),(4,5),(4,6),(4,7),(5,6),(5,7),(6,7)] := by decide
    simp only [ax,ps,cross,total,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil];omega
  rw [←sym]
  calc _ = total axes (fun i=>f i*total axes g) := totalCong axes _ _ (fun i _=>scale axes (f i) g)
       _ = _ := by simpa only [Nat.mul_comm] using scale axes (total axes g) f

private theorem noDiag (v : Axis→Nat) (j k : Nat) (ne : j≠k) :
    total pairs (cross (atom j v) (atom k v))=total axes (atom j v)*total axes (atom k v) := by
  have z:=totalCong axes (fun i=>atom j v i*atom k v i) (fun _=>0) (by
    intro i _;by_cases h:v i=j
    · simp [atom,h,ne]
    · simp [atom,h])
  have t:=pairProd (atom j v) (atom k v);rw [z,const] at t;omega


private theorem allOdds (x y z : Nat) :
    let n:=typeCount x y z
    scoreRoots [x,y,z] pairs=28+2*(n 1*n 2+n 1*n 3+n 2*n 3):=by
  let v:=classes x y z
  have three (p : Pair) (a c : Bool):total [x,y,z] (hit p a c)=hit p a c x+hit p a c y+hit p a c z:=by simp [total];omega
  have bits (p : Pair) : distinctTypes (v p.1) (v p.2)=
      cross (atom 1 v) (atom 2 v) p+cross (atom 1 v) (atom 3 v) p+cross (atom 2 v) (atom 3 v) p := by
    dsimp only [v,classes,atom,cross]
    cases x.testBit p.1.val <;> cases x.testBit p.2.val <;> cases y.testBit p.1.val <;>
      cases y.testBit p.2.val <;> cases z.testBit p.1.val <;> cases z.testBit p.2.val <;> decide
  have eq:=totalCong pairs (fun p=>atPair (fun a c=>total [x,y,z] (hit p a c)%2))
    (fun p=>1+2*(cross (atom 1 v) (atom 2 v) p+cross (atom 1 v) (atom 3 v) p+cross (atom 2 v) (atom 3 v) p)) (by
      intro p _;simp only [three];rw [pairGeom];exact congrArg (fun z=>1+2*z) (bits p))
  have np : pairs.length=28 := by decide
  rw [add,const,np,scale,add,add,noDiag v 1 2 (by decide),noDiag v 1 3 (by decide),noDiag v 2 3 (by decide)] at eq
  exact eq


private theorem scorePerm (l r : List Nat) (h:l.Perm r) (P : List Pair) :scoreRoots l P=scoreRoots r P:=by
  apply totalCong;intro p _
  have each (a b:Bool):total l (hit p a b)=total r (hit p a b):=sumsPerm _ _ (h.map (hit p a b))
  simp only [atPair,each]
private theorem lenThree (l:List Nat) (h:l.length=3):∃u v w,l=[u,v,w]:=by
  cases l with
  |nil=>simp at h
  |cons u l=>cases l with
    |nil=>simp at h
    |cons v l=>cases l with
      |nil=>simp at h
      |cons w l=>cases l with
        |nil=>exact ⟨u,v,w,rfl⟩
        |cons t rest=>simp at h
private theorem dstSym (u v:Nat) : distance u v=distance v u:=by
  apply totalCong;intro i _;simp [ne_comm]
private theorem dstZero (u : Nat):distance u u=0:=by unfold distance;simp only [ne_eq,not_true_eq_false,decide_false,Bool.toNat_false];rw [const];omega
private theorem diam (u v w:Nat) (h:distance u v=4 ∧ distance u w=4 ∧ distance v w=4)
    (x:Nat) (xm:x∈[u,v,w]) (z:Nat) (zm:z∈[u,v,w]):distance x z≤4:=by
  have a:=dstSym u v;have b:=dstSym v w;have c:=dstSym u w
  simp only [List.mem_cons,List.not_mem_nil,or_false] at xm zm
  rcases xm with rfl|rfl|rfl <;>rcases zm with rfl|rfl|rfl <;>first |(rw [dstZero];decide) | omega
/-- Arbitrary physical labels. The first pair is the unique pair at distance four.
The parity side is arbitrary and the other side is unrestricted. -/
theorem unordered466 (g : Graph) (b : Bool) (e:total (shore b) (deg g)=683) (sq:free g)
    (six:SixBound g b) (x y z:Nat) (roots3:(roots g b).Perm [x,y,z])
    (xy:distance x y=4) (xz:distance x z=6) (yz:distance y z=6) :
    ∃ i : Axis,axisCount g b i≤84:=by
  have len:(roots g b).length=3:=roots3.length_eq
  obtain ⟨u,v,w,sorted⟩:=lenThree _ len
  have memx:x∈roots g b:=roots3.mem_iff.mpr (by simp)
  have memz:z∈roots g b:=roots3.mem_iff.mpr (by simp)
  rw [sorted] at memx memz
  have nxz: ¬(distance u v=4 ∧ distance u w=4 ∧ distance v w=4):=by
    intro h
    have low:=diam u v w h x memx z memz
    omega
  obtain ⟨ds,h5,h6,h8⟩:=actualHistogram g b e sq six u v w sorted nxz
  have ds3:=distances x y z
  have abc (a b c : Nat) (ab:a+b=4) (ac:a+c=6) (bc:b+c=6):a=2 ∧ b=2 ∧ c=4:=by omega
  obtain ⟨a,a',c⟩:=abc _ _ _ (ds3.1.symm.trans xy) (ds3.2.1.symm.trans xz) (ds3.2.2.symm.trans yz)
  have oo:=allOdds x y z
  simp only [a,a',c] at oo
  have ztotal:=totalDebit g b six ds h5 h6 h8
  change acc pairs (debit g b)+3*acc pairs (odd g b)=216 at ztotal
  rw [computeRoots,scorePerm _ _ roots3,oo] at ztotal
  apply Classical.byContradiction
  intro n; simp only [not_exists,Nat.not_le] at n
  have bound:=totalLe axes (fun i=>85+atom 1 (classes x y z) i+atom 2 (classes x y z) i) (axisCount g b) (by
    intro i _
    have k:=directional g b six ds h5 h6 h8 i
    rw [computeRoots,scorePerm _ _ roots3,oddAxis] at k
    have ub:=subsetDebit g b i
    have cit:=crossCounts x y z i
    have hi:=n i
    rcases classCases x y z i with l|l|l|l
    · simp [atom,l];omega
    · have sig:=cit.1 l;simp only [a',c] at sig
      rw [sig] at k;simp [atom,l];omega
    · have sig:=cit.2 l;simp only [a,c] at sig
      rw [sig] at k;simp [atom,l];omega
    · simp [atom,l];omega)
  rw [add,add,const,axesLen,edgeSum,e] at bound
  change 8*85+typeCount x y z 1+typeCount x y z 2≤683 at bound;omega

private theorem allCounts (x y z : Nat) : typeCount x y z 0+typeCount x y z 1+typeCount x y z 2+typeCount x y z 3=8 :=by
  have h:=totalCong axes (fun i=>atom 0 (classes x y z) i+atom 1 (classes x y z) i+
    atom 2 (classes x y z) i+atom 3 (classes x y z) i) (fun _=>1) (by
      intro i _;rcases classCases x y z i with w|w|w|w <;>simp [atom,w])
  rw [add,add,add,const,axesLen] at h;exact h
private theorem cross3 (x y z : Nat) (i : Axis) (role:classes x y z i=3) :
    different x y z i=typeCount x y z 1+typeCount x y z 2:=by
  unfold different typeCount;rw [←add];apply totalCong;intro j _
  rcases classCases x y z j with l|l|l|l <;>simp [atom,distinctTypes,role,l]
/-- The stronger physical conclusion for every ordering of the actual full roots. -/
theorem unordered466_le83 (g : Graph) (b : Bool) (e:total (shore b) (deg g)=683) (sq:free g)
    (six:SixBound g b) (x y z:Nat) (roots3:(roots g b).Perm [x,y,z])
    (xy:distance x y=4) (xz:distance x z=6) (yz:distance y z=6) :
    ∃ i : Axis,axisCount g b i≤83:=by
  have len:(roots g b).length=3:=roots3.length_eq
  obtain ⟨u,v,w,sorted⟩:=lenThree _ len
  have memx:x∈roots g b:=roots3.mem_iff.mpr (by simp)
  have memz:z∈roots g b:=roots3.mem_iff.mpr (by simp)
  rw [sorted] at memx memz
  have nxz: ¬(distance u v=4 ∧ distance u w=4 ∧ distance v w=4):=by
    intro h;have h2:=diam u v w h x memx z memz;omega
  obtain ⟨ds,h5,h6,h8⟩:=actualHistogram g b e sq six u v w sorted nxz
  have ds3:=distances x y z
  have abc (a b c : Nat) (ab:a+b=4) (ac:a+c=6) (bc:b+c=6):a=2 ∧ b=2 ∧ c=4:=by omega
  obtain ⟨a,a',c⟩:=abc _ _ _ (ds3.1.symm.trans xy) (ds3.2.1.symm.trans xz) (ds3.2.2.symm.trans yz)
  have geo:=allCounts x y z
  rw [a,a',c] at geo
  have zero:typeCount x y z 0=0:=by omega
  have oo:=allOdds x y z
  simp only [a,a',c] at oo
  have ztotal:=totalDebit g b six ds h5 h6 h8
  change acc pairs (debit g b)+3*acc pairs (odd g b)=216 at ztotal
  rw [computeRoots,scorePerm _ _ roots3,oo] at ztotal
  have full:acc pairs (debit g b)=12:=by omega
  apply Classical.byContradiction
  intro n; simp only [not_exists,Nat.not_le] at n
  have bound:=totalLe axes (fun _=>176) (fun i=>2*axisCount g b i+acc (span i) (debit g b)+
      2*atom 1 (classes x y z) i+2*atom 2 (classes x y z) i+8*atom 0 (classes x y z) i) (by
    intro i _
    have k:=directional g b six ds h5 h6 h8 i
    rw [computeRoots,scorePerm _ _ roots3,oddAxis] at k
    have ub:=subsetDebit g b i;rw [full] at ub
    have cit:=crossCounts x y z i
    have hi:=n i
    have lower6 (e m r:Nat) (pr:48*e=3789+30*m+3*(7+2*6)+r) (ub:r≤12) (lo:83<e):174≤2*e+r:=by omega
    have lower4 (e m r:Nat) (pr:48*e=3789+30*m+3*(7+2*4)+r) (ub:r≤12) (lo:83<e):176≤2*e+r:=by omega
    rcases classCases x y z i with l|l|l|l
    · simp [atom,l];omega
    · have sig:=cit.1 l;simp only [a',c] at sig;rw [sig] at k
      have lo:=lower6 _ _ _ k ub hi;simp [atom,l];omega
    · have sig:=cit.2 l;simp only [a,c] at sig;rw [sig] at k
      have lo:=lower6 _ _ _ k ub hi;simp [atom,l];omega
    · have sig:=cross3 x y z i l;simp only [a,a'] at sig;rw [sig] at k
      have lo:=lower4 _ _ _ k ub hi;simp [atom,l];omega)
  repeat rw [add] at bound
  repeat rw [scale] at bound
  rw [const,axesLen,edgeSum,e,twice,full] at bound
  change _≤2*683+2*12+2*typeCount x y z 1+2*typeCount x y z 2+8*typeCount x y z 0 at bound
  rw [a,a',zero] at bound;omega
#print axioms unordered466_le83
#print axioms unordered466
#print axioms actualHistogram
#print axioms oddAxis
#print axioms noHigh466
end Transport65
