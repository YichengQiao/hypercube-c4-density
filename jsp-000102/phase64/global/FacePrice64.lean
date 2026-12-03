import PhysicalPrice64
namespace FacePrice64
open Full62 Lift62 Parity63 Matching64 PriceData64 PhysicalPrice64
set_option maxRecDepth 30000
set_option maxHeartbeats 12000000
abbrev Degrees (g : Graph) := ∀x∈shore false,deg g x=4 ∨ deg g x=5 ∨ deg g x=6 ∨ deg g x=8
private theorem capDegree (v : Axis→Bool) (p : Pair) (hp : p∈pairs) :
    localDegree v p≤6 := by
  have size (q : Pair) (h : q∈pairs) : (axes.filter (fun i=>i != q.1 && i != q.2)).length=6 := by
    decide +revert +kernel
  have h:=totalLe (axes.filter (fun i=>i != p.1 && i != p.2)) (fun i=>(v i).toNat)
      (fun _=>1) (fun _ _=>Bool.toNat_le _)
  rw [const,size _ hp] at h;exact h
private theorem cellSize (b : Bool) (p : Pair) (hp : p∈pairs) (a c : Bool) :
    (cell (shore b) p a c).length=32 := by decide +revert +kernel
private theorem countAll (g : Graph) (side : Bool) (p : Pair) (hp : p∈pairs) (a b : Bool) :
    marked g side p a b ≤ faceTotal g side isFull p a b := by
  apply totalLe
  intro x _
  cases hc : complete g x with
  |false=>simp [h,hc]
  |true=>
    have size (q : Pair) (hq : q∈pairs) : (axes.filter (fun i=> i != q.1 && i != q.2)).length=6 := by
      decide +revert +kernel
    have e:=totalCong (axes.filter (fun i=>i != p.1 && i != p.2))
      (fun i=>(on g x i).toNat) (fun _=>1) (by
        intro i hi;have r:=List.all_eq_true.mp hc i (List.mem_filter.mp hi).1;simp [r])
    rw [const,size _ hp] at e
    have v : localDegree (on g x) p=6 :=e
    simp [h,hc,isFull,v]

private theorem rootFilter (l : List Nat) (g : Graph) (p : Pair) (a b : Bool) :
   total (cell l p a b) (h g)=total (l.filter (complete g)) (Triple63.hit p a b) := by
  induction l with
  |nil=>rfl
  |cons x t ih=>
    cases hi : ((x.testBit p.1.val == a) && (x.testBit p.2.val == b)) <;> cases hh : complete g x <;>
      simp [cell,List.filter_cons,hi,hh,total,h,Triple63.hit] at ih ⊢ <;> omega
private theorem markedThree (g : Graph) (p : Pair) (a b : Bool) (roots : Triple63.roots g false=[0,15,51]) :
    marked g false p a b=Triple63.hit p a b 0+Triple63.hit p a b 15+Triple63.hit p a b 51 := by
  unfold marked;rw [rootFilter];change total (Triple63.roots g false) _=_
  rw [roots];simp [total];omega


def rslice (r : Row) := (shore false).filter (active r)
private theorem sumFilter (l : List Nat) (f : Nat→Bool) (w : Nat→Nat) :
    total l (fun x=>if f x then w x else 0)=total (l.filter f) w := by
  induction l with
  |nil=>rfl
  |cons x l ih=>cases e:f x <;> simp [total,List.filter_cons,e] at ih ⊢ <;>omega
private theorem asSlice (r : Row) (g : Graph) : total (shore false) (fun x=>charge r x (on g x))=
    total (rslice r) (fun x=>localTerm r (on g x)) :=sumFilter _ _ _
private def nearby (r : Row) (x y : Nat) := x==y || pairs.any (fun p=>
  r.dims.testBit p.1.val && r.dims.testBit p.2.val && step (step x p.1) p.2==y)
private def known (r : Row) := total theRoots (Triple63.hit (r.i,r.j) r.a r.b)
private theorem catalogue : rows.all (fun r=> if r.kind=0 then decide (1≤r.upper) &&
    (rslice r).all (fun x=>(rslice r).all (nearby r x))
    else decide ((r.i,r.j)∈pairs ∧ (r.kind=1 ∧ ((known r≥1 ∧ r.upper≥219) ∨
      (known r≥3 ∧ r.upper≥216)) ∨ r.kind=2 ∧ 348≤r.upper)))=true := by decide +kernel

private theorem atMostOne (l : List Nat) (f : Nat→Bool) (nd : l.Nodup)
    (h : ∀x∈l,∀y∈l,x≠y→f x=true→f y=true→False) : total l (fun x=>(f x).toNat)≤1 := by
  induction l with
  |nil=>simp [total]
  |cons x l ih=>
    obtain ⟨nmem,nt⟩:=List.nodup_cons.mp nd
    have ht:=ih nt (fun u hu v hv=>h u (List.mem_cons_of_mem _ hu) v (List.mem_cons_of_mem _ hv))
    have consEq:total (x::l) (fun u=>(f u).toNat)=(f x).toNat+total l (fun u=>(f u).toNat):=rfl
    rw [consEq]
    cases e:f x with
    |false=>simpa using ht
    |true=>
      have zero:=totalCong l (fun u=>(f u).toNat) (fun _=>0) (by
        intro u hu;cases eu:f u with
        |false=>simp [eu]
        |true=>exact False.elim (h x (by simp) u (List.mem_cons_of_mem _ hu) (fun eq=>nmem (eq ▸ hu)) e eu))
      rw [const] at zero;simp [zero]

private theorem small (g : Graph) (sq : free g) (r : Row) (hr : r∈rows) (kind:r.kind=0) : rowValid g r := by
  have z:=List.all_eq_true.mp catalogue r hr
  simp only [kind,if_true,Bool.and_eq_true_iff,decide_eq_true_eq] at z
  have nd:(rslice r).Nodup:=((List.nodup_range.filter _).filter _)
  have contact:=atMostOne (rslice r) (fun x=>armFull r (on g x)) nd (by
    intro x hx y hy ne fx fy
    have nb:=List.all_eq_true.mp (List.all_eq_true.mp z.2 x hx) y hy
    simp only [nearby,Bool.or_eq_true,beq_iff_eq,ne,false_or,List.any_eq_true] at nb
    obtain ⟨p,pm,hp⟩:=nb
    obtain ⟨ij,eq⟩:=Bool.and_eq_true_iff.mp hp
    obtain ⟨i,j⟩:=Bool.and_eq_true_iff.mp ij
    have arm (u : Nat) (full : armFull r (on g u)=true) (a : Axis) (ha:r.dims.testBit a.val=true) : on g u a=true:=by
      have allaxis : ∀ a : Axis, a∈axes:=by decide +kernel
      have h:=List.all_eq_true.mp full a (allaxis a)
      simpa [ha] using h
    have diff (a:Pair) (ha:a∈pairs) : a.1≠a.2:=by decide +revert +kernel
    have realEq:=beq_iff_eq.mp eq
    subst y
    exact noOpposite g sq x (List.mem_range.mp (List.mem_filter.mp (List.mem_filter.mp hx).1).1) _ _
      (diff p pm) (arm x fx _ i) (arm x fx _ j) (arm _ fy _ i) (arm _ fy _ j))
  unfold rowValid;rw [asSlice]
  simpa [localTerm,kind] using (Nat.le_trans contact z.1)

private theorem numeric1 (S c L k t u y : Nat) (z:4*S+2*c≤632+5*L) (res:S+L=32+c+3*t)
    (q:k≤c) (lowEq:L≤1) (sum:y+c+2*L=S+64)
    (ub:(k≥1 ∧ u≥219) ∨ (k≥3 ∧ u≥216)) : y≤u:=by
  rcases ub with eq|eq <;> omega
private theorem numeric2 (S c L t u y : Nat) (z:4*S+2*c≤632+5*L) (res:S+L=32+c+3*t)
    (lowEq:L≤1) (sum:y+L=2*S+c+32) (ub:u≥348) : y≤u:=by omega

private theorem large (g : Graph) (six : SixBound g false) (ds : Degrees g)
    (h4 : hist g false 4=1) (rs : Triple63.roots g false=theRoots)
    (r : Row) (hr:r∈rows) (not0:r.kind≠0) : rowValid g r := by
  have cat:=List.all_eq_true.mp catalogue r hr
  simp only [not0,if_false,decide_eq_true_eq] at cat
  let p:Pair:=(r.i,r.j)
  let l:=cell (shore false) p r.a r.b
  let d:=fun x=>localDegree (on g x) p
  have hp:p∈pairs:=cat.1
  have z:=six p hp r.a r.b
  change total l (fun x=>4*c3 (d x)+2*isFull (d x))≤632+5*total l (fun x=>low (d x)) at z
  rw [add,scale,scale] at z
  have point (i : Fin 7) : c3 i.val+low i.val=1+isFull i.val+3*extra i.val := by decide +revert +kernel
  have res:=totalCong l (fun x=>c3 (d x)+low (d x)) (fun x=>1+isFull (d x)+3*extra (d x))
      (fun x _=>point ⟨_,Nat.lt_succ_of_le (capDegree _ _ hp)⟩)
  rw [add,add,add,const,scale,cellSize false p hp] at res
  have q:=countAll g false p hp r.a r.b
  have mark : marked g false p r.a r.b=known r:=by
    unfold marked;rw [rootFilter];change total (Triple63.roots g false) _=_;rw [rs];rfl
  rw [mark] at q
  change known r ≤ total l (fun x=>isFull (d x)) at q
  have lowEq:=lowSide g false ds h4 p hp r.a r.b
  change total l (fun x=>low (d x)) ≤1 at lowEq
  have slice:rslice r=l:=by
    change (shore false).filter (active r)=(shore false).filter _
    apply congrArg (fun f:Nat→Bool=>(shore false).filter f)
    funext x;unfold active;rw [if_neg not0]
  unfold rowValid;rw [asSlice,slice]
  rcases cat.2 with ⟨k,ub⟩|⟨k,ub⟩
  · have val (i : Fin 7) : (c3 i.val+2-isFull i.val-2*low i.val)+isFull i.val+2*low i.val=c3 i.val+2 :=by decide +revert +kernel
    have sum:=totalCong l (fun x=>localTerm r (on g x)+isFull (d x)+2*low (d x)) (fun x=>c3 (d x)+2) (by
      intro x _;simpa only [localTerm,k,if_true,reduceCtorEq,if_false,d,p] using val ⟨_,Nat.lt_succ_of_le (capDegree (on g x) p hp)⟩)
    rw [add,add,scale,add,const,cellSize false p hp] at sum
    exact numeric1 _ _ _ _ _ _ _ z res q lowEq sum ub
  · have val (i : Fin 7) : (2*c3 i.val+isFull i.val+1-low i.val)+low i.val=2*c3 i.val+isFull i.val+1 :=by decide +revert +kernel
    have n1:r.kind≠1:=by omega
    have sum:=totalCong l (fun x=>localTerm r (on g x)+low (d x)) (fun x=>2*c3 (d x)+isFull (d x)+1) (by
      intro x _;simpa only [localTerm,not0,n1,if_false,d,p] using val ⟨_,Nat.lt_succ_of_le (capDegree (on g x) p hp)⟩)
    rw [add,add,add,scale,const,cellSize false p hp] at sum
    exact numeric2 _ _ _ _ _ _ z res lowEq sum ub

theorem commonPrice (g : Graph) (sq : free g) (six : SixBound g false) (ds : Degrees g)
    (h4 : hist g false 4=1) (h5 : hist g false 5=89) (h6 : hist g false 6=35) (h8 : hist g false 8=3)
    (rs : Triple63.roots g false=theRoots) : 2603*commonEdges g≤441705 :=
  aggregate g sq rs ds h4 h5 h6 h8 (fun r hr=>by
    by_cases k:r.kind=0
    · exact small g sq r hr k
    · exact large g six ds h4 rs r hr k)
theorem rare169 (g : Graph) (sq : free g) (six : SixBound g false) (ds : Degrees g)
    (h4 : hist g false 4=1) (h5 : hist g false 5=89) (h6 : hist g false 6=35) (h8 : hist g false 8=3)
    (rs : Triple63.roots g false=theRoots) : commonEdges g≤169 :=by
  have z:=commonPrice g sq six ds h4 h5 h6 h8 rs;omega
/-- Every direction is counted once from each selected edge's even endpoint. -/
def dirCount (g : Graph) (i : Axis) := total (shore false) (fun x=>(on g x i).toNat)
theorem weakDirection (g : Graph) (sq : free g) (six : SixBound g false) (ds : Degrees g)
    (h4 : hist g false 4=1) (h5 : hist g false 5=89) (h6 : hist g false 6=35) (h8 : hist g false 8=3)
    (rs : Triple63.roots g false=theRoots) : dirCount g 6≤84 ∨ dirCount g 7≤84 :=by
  have bound:=rare169 g sq six ds h4 h5 h6 h8 rs
  unfold commonEdges common at bound;rw [add] at bound
  change dirCount g 6+dirCount g 7≤169 at bound;omega
theorem noAll85 (g : Graph) (sq : free g) (six : SixBound g false) (ds : Degrees g)
    (h4 : hist g false 4=1) (h5 : hist g false 5=89) (h6 : hist g false 6=35) (h8 : hist g false 8=3)
    (rs : Triple63.roots g false=theRoots) : ¬∀i:Axis,85≤dirCount g i:=by
  intro high
  rcases weakDirection g sq six ds h4 h5 h6 h8 rs with left|right
  · have :=high 6;omega
  · have :=high 7;omega
#print axioms weakDirection
#print axioms noAll85
#print axioms commonPrice
#print axioms rare169
end FacePrice64
