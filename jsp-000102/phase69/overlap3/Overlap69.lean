import Quarter69
namespace Overlap69
open Quarter69
set_option maxRecDepth 12000
set_option maxHeartbeats 2000000

def vertices := List.finRange 32
def dirs := List.finRange 5
def miss (a : Graph) (x : V) := (!a.cross x).toNat
def flip (x : V) (i : Axis) : V := ⟨(x.val ^^^ 2^i.val)%32,by omega⟩
def lower (x : V) (i : Axis) : V := if x.val.testBit i.val then flip x i else x
def atX (a : Graph) (l : Bool) (x : V) (i : Axis) := a.on l i (lower x i)
def double (g : Graph) (x : V) (i : Axis) := atX g false x i && atX g true x i
def strong (g : Graph) (x : V) := dirs.any (double g x)
def weak (g : Graph) := sumOn vertices fun x=>(!strong g x).toNat
abbrev Join := Bool → V → Bool
def joinSize (s : Join) := sumOn vertices fun x=>(s false x).toNat+(s true x).toNat
/-- These are the squares crossing the interface, tested at the two actual endpoints. -/
structure Clean (a b : Graph) (s : Join) : Prop where
  cross : ∀x, ¬(a.cross x=true ∧ b.cross x=true ∧ s false x=true ∧ s true x=true)
  side : ∀l x i, ¬(atX a l x i=true ∧ atX b l x i=true ∧ s l x=true ∧ s l (flip x i)=true)

private theorem add (xs : List α) (f g : α→Nat) :
    sumOn xs (fun x=>f x+g x)=sumOn xs f+sumOn xs g := by
  induction xs with
  |nil=>rfl
  |cons _ _ ih=>simp only [sumOn,List.map_cons,List.sum_cons] at *;omega
private theorem le (xs : List α) (f g : α→Nat) (p : ∀x∈xs, f x≤g x) :
    sumOn xs f≤sumOn xs g := by
  induction xs with
  |nil=>exact Nat.le_refl _
  |cons x xs ih=>exact Nat.add_le_add (p x (by simp)) (ih (fun y hy=>p y (by simp [hy])))
private theorem equalSlots (xs : List α) (f g : α→Nat) (p : ∀x∈xs,f x≤g x)
    (eq : sumOn xs f=sumOn xs g) : ∀x∈xs,f x=g x := by
  induction xs with
  |nil=>simp
  |cons x xs ih=>
    have a:=p x (by simp)
    have c : ∀y∈xs,f y≤g y :=fun y hy=>p y (by simp [hy])
    have b:=le xs f g c
    change f x+sumOn xs f=g x+sumOn xs g at eq
    intro y hy
    rcases List.mem_cons.mp hy with rfl|hy
    · omega
    · exact ih c (by omega) y hy
private theorem perm {xs ys : List α} (h : xs.Perm ys) (f : α→Nat) : sumOn xs f=sumOn ys f:=by
  induction h with
  |nil=>rfl
  |cons _ _ ih=>simp only [sumOn,List.map_cons,List.sum_cons] at *;omega
  |swap=>simp only [sumOn,List.map_cons,List.sum_cons];omega
  |trans _ _ ih jh=>exact ih.trans jh
private theorem app (xs ys : List Nat) : (xs++ys).sum=xs.sum+ys.sum:=by
  induction xs with
  |nil=>simp
  |cons _ _ ih=>simp only [List.cons_append,List.sum_cons,ih];omega
private theorem fixed (xs : List α) (n : Nat) : sumOn xs (fun _=>n)=xs.length*n := by
  induction xs with
  |nil=>simp [sumOn]
  |cons _ _ ih=>simp only [sumOn,List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul] at *;omega

private theorem slotGeom (x : V) (i : Axis) :
    lower x i ∈ starts i ∧ lower x i ≠ up (lower x i) i ∧
    ((lower x i=x ∧ up (lower x i) i=flip x i) ∨
     (lower x i=flip x i ∧ up (lower x i) i=x)) :=by decide +revert +kernel
private theorem pairing (i : Axis) :
    ((starts i)++(starts i).map (fun x=>up x i)).Perm vertices ∧ (starts i).length=16 :=
  by decide +revert +kernel
private theorem sideFacts (a : Graph) (fa : Free a) (x : V) (i : Axis)
    (onBoth : double a x i=true) : (a.cross x).toNat+(a.cross (flip x i)).toNat≤1 :=by
  obtain ⟨h,_,ends⟩:=slotGeom x i
  have bit : (lower x i).val.testBit i.val=false:=by simpa using (List.mem_filter.mp h).2
  have sq:=fa.2 i _ bit
  obtain ⟨c,d⟩:=Bool.and_eq_true_iff.mp onBoth
  have bad : ¬(a.cross (lower x i)=true ∧ a.cross (up (lower x i) i)=true) :=
    fun z=>sq ⟨c,d,z⟩
  rcases ends with ⟨e,f⟩|⟨e,f⟩ <;> rw [f,e] at bad <;>
    cases u:a.cross x <;>cases v:a.cross (flip x i) <;>simp_all

theorem saturated (a : Graph) (fa : Free a) (h : holes a=3) (e : horizontal a=95)
    (x : V) (hole : a.cross x=false) (i : Axis) :
    double a x i=true ∧ a.cross (flip x i)=true :=by
  have cc : ∀d∈dirs,column a d≤19:=by
    intro d _;have p:=columnCap a fa d;omega
  have eq : sumOn dirs (column a)= sumOn dirs (fun _=>19):=by
    unfold column;rw [add,fixed];change horizontal a=5*19;omega
  have imem : i∈dirs:=by decide +revert +kernel
  have ci : column a i=19:=equalSlots dirs (column a) (fun _=>19) cc eq i imem
  let val (w : V) := (a.on false i w).toNat+(a.on true i w).toNat
  let lim (w : V) := 1+miss a w+miss a (up w i)
  have cap : ∀w∈starts i,val w≤lim w :=by
    intro w hw
    have bit : w.val.testBit i.val=false:=by simpa using (List.mem_filter.mp hw).2
    have bad:=fa.2 i w bit
    unfold val lim miss
    cases q:a.on false i w <;>cases r:a.on true i w <;>
      cases s:a.cross w <;>cases t:a.cross (up w i) <;>simp_all
  have pe:=perm (pairing i).1 (miss a)
  simp only [sumOn,List.map_append,List.map_map,Function.comp_def,app] at pe
  change sumOn (starts i) (miss a)+sumOn (starts i) (fun w=>miss a (up w i))=holes a at pe
  have ce : sumOn (starts i) val=sumOn (starts i) lim:=by
    unfold val lim;rw [add,add,add,fixed,(pairing i).2]
    change column a i=16*1+sumOn (starts i) (miss a)+sumOn (starts i) (fun w=>miss a (up w i))
    omega
  obtain ⟨hl,_,ends⟩:=slotGeom x i
  have key:=equalSlots (starts i) val lim cap ce (lower x i) hl
  change (atX a false x i).toNat+(atX a true x i).toNat =
      1+miss a (lower x i)+miss a (up (lower x i) i) at key
  rcases ends with ⟨u,v⟩|⟨u,v⟩ <;>rw [v,u] at key <;>
    cases q:atX a false x i <;>cases r:atX a true x i <;>cases s:a.cross (flip x i) <;>
    simp [miss,hole,q,r,s,double] at key ⊢

private theorem undo (x : V) (i : Axis) : flip (flip x i) i=x := by decide +revert +kernel
private theorem diag (x : V) (i j : Axis) (lt : i.val<j.val) :
    let z:=lower (lower x i) j
    let y:=flip (flip x i) j
    z.val.testBit i.val=false ∧ z.val.testBit j.val=false ∧
    (z=lower x i ∨ z=lower y i) ∧ (z=lower x j ∨ z=lower y j) ∧
    (up z j=lower x i ∨ up z j=lower y i) ∧ (up z i=lower x j ∨ up z i=lower y j) :=by
  native_decide +revert
private theorem noCommon (a : Graph) (fa : Free a) (h : holes a=3) (e : horizontal a=95)
    (x y : V) (u : a.cross x=false) (v : a.cross y=false) (i j : Axis) (lt : i.val<j.val)
    (bad : flip x i=flip y j) : False:=by
  have eq : flip (flip x i) j=y :=by rw [bad,undo]
  have q:=diag x i j lt;rw [eq] at q
  obtain ⟨zi,zj,p,r,s,t⟩:=q
  have on (d : Axis) (z : V) (w : z=lower x d ∨ z=lower y d) : a.on false d z=true :=by
    rcases w with rfl | rfl
    · exact (Bool.and_eq_true_iff.mp (saturated a fa h e x u d).1).1
    · exact (Bool.and_eq_true_iff.mp (saturated a fa h e y v d).1).1
  exact fa.1 false i j _ lt zi zj ⟨on i _ p,on j _ r,on i _ s,on j _ t⟩
theorem separated (a : Graph) (fa : Free a) (h : holes a=3) (e : horizontal a=95)
    (x y : V) (u : a.cross x=false) (v : a.cross y=false) (diff : x≠y) (i j : Axis) :
    flip x i≠flip y j:=by
  intro bad
  by_cases eq : i=j
  · subst j;have z:=congrArg (fun w=>flip w i) bad;simp only [undo] at z;exact diff z
  by_cases ij : i.val<j.val
  · exact noCommon a fa h e x y u v i j ij bad
  · have ne : i.val≠j.val:=fun w=>eq (Fin.ext w)
    have ji:j.val<i.val:=by omega
    exact noCommon a fa h e y x v u j i ji bad.symm

def debit (a : Graph) (s : Join) (x : V) :=miss a x+(!s false x).toNat+(!s true x).toNat
def slack (a b : Graph) (s : Join) (x : V) :=debit a s x-(b.cross x).toNat
private theorem account (a b : Graph) (s : Join) (c : Clean a b s) (x : V) :
    slack a b s x + (b.cross x).toNat + ((s false x).toNat+(s true x).toNat) = miss a x+2 :=by
  have p:=c.cross x
  unfold slack debit miss
  cases q:a.cross x <;>cases r:b.cross x <;> cases f:s false x <;>cases t:s true x <;>simp_all
private theorem noPair (x y : Bool) (bad : ¬(x=true ∧ y=true)) :
    x.toNat+y.toNat≤1:=by cases x <;>cases y <;>simp_all
/-- A physically doubled edge in both rooms charges two units on its endpoints. -/
theorem charge (a b : Graph) (s : Join) (fb : Free b) (c : Clean a b s)
    (x : V) (hx : a.cross x=false) (i : Axis) (l : double a x i=true) (r : double b x i=true) :
    2≤slack a b s x+slack a b s (flip x i):=by
  have ca:=account a b s c x
  have cb:=account a b s c (flip x i)
  have v:=sideFacts b fb x i r
  obtain ⟨lf,lt⟩:=Bool.and_eq_true_iff.mp l
  obtain ⟨rf,rt⟩:=Bool.and_eq_true_iff.mp r
  have f:=noPair _ _ (fun h=>c.side false x i ⟨lf,rf,h⟩)
  have t:=noPair _ _ (fun h=>c.side true x i ⟨lt,rt,h⟩)
  have m:miss a x=1:=by simp [miss,hx]
  omega

private theorem bits (xs : List V) (p : V→Bool) :
    (xs.filter p).length=sumOn xs (fun x=>(p x).toNat) := by
  induction xs with
  |nil=>rfl
  |cons x xs ih=>cases q:p x <;>simp [sumOn,q,Bool.toNat] at * <;>omega
private theorem two (xs : List V) (n : 2≤xs.length) (unique : xs.Nodup) :
    ∃x∈xs,∃y∈xs,x≠y:=by
  cases xs with
  |nil=>simp at n
  |cons x xs=>
    cases xs with
    |nil=>simp at n
    |cons y ys=>
      have no: x∉y::ys:=(List.nodup_cons.mp unique).1
      refine ⟨x,by simp,y,by simp,?_⟩
      simp_all
private theorem goodTwo (a b : Graph) (h : holes a=3) (w : weak b≤1) :
    ∃ x y : V, x≠y ∧ a.cross x=false ∧ a.cross y=false ∧
    strong b x=true ∧ strong b y=true:=by
  let p:=fun x=>(!a.cross x) && strong b x
  have point (x : V) : miss a x≤(p x).toNat+(!strong b x).toNat:=by
    unfold p miss;cases a.cross x <;> cases strong b x <;>decide
  have v:=le vertices _ _ (fun x _=>point x)
  rw [add,←bits vertices p] at v
  change holes a≤(vertices.filter p).length+weak b at v
  have nodup : vertices.Nodup:=by decide +kernel
  obtain ⟨x,hx,y,hy,ne⟩:=two (vertices.filter p) (by omega) (nodup.filter p)
  have u:=Bool.and_eq_true_iff.mp (List.mem_filter.mp hx).2
  have t:=Bool.and_eq_true_iff.mp (List.mem_filter.mp hy).2
  exact ⟨x,y,ne,by simpa using u.1,by simpa using t.1,u.2,t.2⟩

private def pick (f : V→Nat) (x y : V) := if x=y then f y else 0
private theorem uniqueEntry (x : V) : vertices.filter (fun y=>x==y)=[x]:=by native_decide +revert
private theorem select (f : V→Nat) (x : V) : sumOn vertices (pick f x)=f x:=by
  have id (xs : List V) : sumOn xs (pick f x)=sumOn (xs.filter (fun y=>x==y)) f:= by
    induction xs with
    |nil=>rfl
    |cons y ys ih=>by_cases eq : x=y <;>simp [sumOn,pick,eq] at * <;>omega
  rw [id,uniqueEntry];simp [sumOn]
private theorem fourSum (f : V→Nat) (x p y q : V)
    (xp:x≠p) (xy:x≠y) (xq:x≠q) (py:p≠y) (pq:p≠q) (yq:y≠q) :
    f x+f p+f y+f q≤sumOn vertices f:=by
  have point (z : V) : pick f x z+pick f p z+pick f y z+pick f q z≤f z:=by
    unfold pick
    by_cases a:x=z <;>by_cases b:p=z <;>by_cases c:y=z <;>by_cases d:q=z <;>simp_all
  have res:=le vertices _ _ (fun z _=>point z)
  simpa only [add,select] using res

/-- Geometric bound on the actual 64 joining bits. It assumes only that the
    high room has at most one address without an incident doubled horizontal. -/
theorem bound (a b : Graph) (s : Join) (fa : Free a) (fb : Free b) (c : Clean a b s)
    (h : holes a=3) (e : horizontal a=95) (v : vertical b=23) (w : weak b≤1) :
    joinSize s≤40:=by
  obtain ⟨x,y,xy,hx,hy,bx,by'⟩:=goodTwo a b h w
  unfold strong at bx by'
  obtain ⟨i,_,di⟩:=List.any_eq_true.mp bx
  obtain ⟨j,_,dj⟩:=List.any_eq_true.mp by'
  obtain ⟨li,pi⟩:=saturated a fa h e x hx i
  obtain ⟨lj,pj⟩:=saturated a fa h e y hy j
  have first:=charge a b s fb c x hx i li di
  have second:=charge a b s fb c y hy j lj dj
  have distinct (u w : V) (m : a.cross u=false) (n : a.cross w=true) : u≠w:=by
    intro bad;rw [bad,n] at m;exact Bool.noConfusion m
  have tot:=fourSum (slack a b s) x (flip x i) y (flip y j)
    (distinct x (flip x i) hx pi) xy (distinct x (flip y j) hx pj) (Ne.symm (distinct y (flip x i) hy pi))
    (separated a fa h e x y hx hy xy i j) (distinct y (flip y j) hy pj)
  have z:=congrArg (sumOn vertices) (funext (account a b s c))
  rw [add,add,add,add,fixed] at z
  have jn : joinSize s=sumOn vertices (fun x=>(s false x).toNat)+
    sumOn vertices (fun x=>(s true x).toNat):=add _ _ _
  rw [←jn] at z
  change sumOn vertices (slack a b s)+vertical b+joinSize s=holes a+32*2 at z
  omega

#print axioms bound
end Overlap69
