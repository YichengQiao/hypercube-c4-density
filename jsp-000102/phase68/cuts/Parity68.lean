import Physical66
namespace Parity68
open Full62
open Transfer63 (tot totalAdd totalConst permTotal)
set_option maxRecDepth 50000
set_option maxHeartbeats 14000000

/-- A side of the two-coordinate parity cut in the original labelled Q8. -/
def side (i j : Axis) (x : Nat) := (x.testBit i.val).xor (x.testBit j.val)
def lows (d : Axis) := (List.range 256).filter (fun x=> !x.testBit d.val)
def base (h i j : Axis) (b : Bool) := (lows h).filter (fun x=>side i j x == b)
def slot (h i j d : Axis) (b : Bool) := (base h i j b).filter (fun x=> !x.testBit d.val)
def axes5 (h i j : Axis) := axes.filter (fun d=> d != h && d != i && d != j)
def hole (g : Graph) (h : Axis) (x : Nat) := (!(on g x h)).toNat
def holes (g : Graph) (h i j : Axis) (b : Bool) := tot (base h i j b) (hole g h)
def count (g : Graph) (d : Axis) (xs : List Nat) := tot xs (fun x=>(on g x d).toNat)
def pair (g : Graph) (h d : Axis) (x : Nat) := (on g x d).toNat+(on g (step x h) d).toNat
def column (g : Graph) (h i j d : Axis) (b : Bool) := tot (slot h i j d b) (pair g h d)
def plane (g : Graph) (h i j : Axis) (b : Bool) := tot (axes5 h i j) (fun d=>column g h i j d b)
def physicalSheet (h i j d : Axis) (b a l : Bool) :=
  (lows d).filter (fun x=>side i j x == b && (x.testBit i.val == a) && (x.testBit h.val == l))
def sheet (g : Graph) (h i j : Axis) (b a l : Bool) :=
  tot (axes5 h i j) (fun d=>count g d (physicalSheet h i j d b a l))
def distinct (h i j : Axis) := h≠i ∧ h≠j ∧ i≠j
instance (h i j : Axis) : Decidable (distinct h i j) := by unfold distinct;infer_instance

private theorem append (v w : List α) (f : α→Nat) : tot (v++w) f=tot v f+tot w f := by
  induction v with
  | nil=>simp [tot]
  | cons x xs ih=>simp only [List.cons_append,tot,List.map_cons,List.sum_cons] at *;omega
private theorem mapped (v : List α) (f : α→β) (p : β→Nat) :
    tot (v.map f) p=tot v (fun x=>p (f x)) := by simp [tot,List.map_map,Function.comp_def]
private theorem geom (h i j d : Axis) (b : Bool) (ne : distinct h i j) (hd : d ∈ axes5 h i j) :
    let S:=slot h i j d b
    let T:=slot h i j d (!b)
    S.length=32 ∧
    (S++S.map (fun x=>step x d)).Perm (base h i j b) ∧
    ((S++S.map (fun x=>step x h))++(T++T.map (fun x=>step x h))).Perm (lows d) ∧
    (S++S.map (fun x=>step x h)).Perm
      (((physicalSheet h i j d b false false++physicalSheet h i j d b false true)++
          physicalSheet h i j d b true false)++physicalSheet h i j d b true true) := by
  native_decide +revert
private theorem size (h i j : Axis) (ne : distinct h i j) : (axes5 h i j).length=5 := by
  decide +revert +kernel
private theorem parts (g : Graph) (h i j d : Axis) (b : Bool) (ne : distinct h i j) (hd : d∈axes5 h i j) :
    column g h i j d b + column g h i j d (!b) = Physical66.direction g d ∧
    column g h i j d b =
      ((count g d (physicalSheet h i j d b false false)+count g d (physicalSheet h i j d b false true))+
          count g d (physicalSheet h i j d b true false))+count g d (physicalSheet h i j d b true true) := by
  let f:=fun x=>(on g x d).toNat
  have z:=geom h i j d b ne hd
  have p:=permTotal _ _ z.2.2.1 f
  have q:=permTotal _ _ z.2.2.2 f
  simp only [append,mapped] at p q
  have c (v : Bool) : column g h i j d v = count g d (slot h i j d v) + tot (slot h i j d v) (fun x=>f (step x h)) := totalAdd _ _ _
  rw [c,c]; exact And.intro p q

private theorem slotCap (g : Graph) (sq : free g) (h i j d : Axis) (b : Bool)
    (ne : distinct h i j) (hd : d∈axes5 h i j) :
    column g h i j d b ≤ 32+holes g h i j b := by
  let S:=slot h i j d b
  have dh : d≠h := ((by simpa [axes5] using (List.mem_filter.mp hd).2 : (d≠h∧d≠i)∧d≠j)).1.1
  have term (x : Nat) (hx : x∈S) : pair g h d x ≤ 1+(hole g h x+hole g h (step x d)) := by
    have bound : x<256 := List.mem_range.mp (List.mem_filter.mp (List.mem_filter.mp (List.mem_filter.mp hx).1).1).1
    have no:=sq x bound d h dh
    cases a:on g x d <;> cases c:on g x h <;> cases t:on g (step x d) h <;>
      cases z:on g (step x h) d <;> simp_all [pair,hole]
  have lim:=Transfer63.totalLe S _ _ term
  have perm:=geom h i j d b ne hd
  have eq:=permTotal _ _ perm.2.1 (hole g h)
  rw [append,mapped] at eq
  rw [totalAdd,totalConst,totalAdd] at lim
  change tot S (hole g h) + tot S (fun x=>hole g h (step x d))=tot (base h i j b) (hole g h) at eq
  change tot S (pair g h d) ≤ 32+tot (base h i j b) (hole g h)
  rw [←eq];rw [show S.length=32 from perm.1] at lim;exact lim

theorem cut (g : Graph) (sq : free g) (h i j : Axis) (ne : distinct h i j)
    (lights : ∀d∈axes5 h i j,Physical66.direction g d=85)
    (q5 : ∀ b a l,sheet g h i j b a l≤56) (b : Bool) :
    9≤holes g h i j b := by
  let K:=axes5 h i j
  have near:=Transfer63.totalLe K _ _ (fun d hd=>slotCap g sq h i j d b ne hd)
  rw [totalConst,size h i j ne] at near
  have totals:=Transfer63.totalLe K (fun _=>85) (fun d=>column g h i j d b+column g h i j d (!b))
    (fun d hd=>Nat.le_of_eq ((lights d hd).symm.trans (parts g h i j d b ne hd).1.symm))
  rw [totalConst,size h i j ne,totalAdd] at totals
  have farEq:= congrArg List.sum (List.map_congr_left (l:=K) (fun d hd=>(parts g h i j d (!b) ne hd).2))
  change tot K (fun d=>column g h i j d (!b))=tot K _ at farEq
  rw [totalAdd,totalAdd,totalAdd] at farEq
  have a:=q5 (!b) false false;have c:=q5 (!b) false true
  have e:=q5 (!b) true false;have f:=q5 (!b) true true
  unfold sheet at a c e f
  dsimp only [K] at *
  omega

def regionH (g : Full62.Graph) (h i j : Axis) (b a : Bool) :=
  tot ((base h i j b).filter (fun x=>x.testBit i.val == a)) (hole g h)
def prism (g : Full62.Graph) (h i j : Axis) (b a : Bool) :=
  sheet g h i j b a false + sheet g h i j b a true
/-- Uniform physical two-Q5 capacities for at most nine missing vertical edges. -/
def price (k : Nat) := [80,85,90,95,100,101,105,107,108,109][k]?.getD 112

private theorem partition (xs : List Nat) (d : Axis) (f : Nat→Nat) :
  tot (xs.filter (fun x=>x.testBit d.val == false)) f +
  tot (xs.filter (fun x=>x.testBit d.val == true)) f=tot xs f := by
  induction xs with
  |nil=>rfl
  |cons x xs ih=>cases q:x.testBit d.val <;> simp [tot,List.filter_cons,q] at * <;>omega
private theorem splitPlane (g : Full62.Graph) (h i j : Axis) (ne : distinct h i j) (b : Bool) :
    plane g h i j b = prism g h i j b false+prism g h i j b true := by
  have eq:= congrArg List.sum (List.map_congr_left (l:=axes5 h i j) (fun d hd=>(parts g h i j d b ne hd).2))
  change plane g h i j b=tot (axes5 h i j) _ at eq
  rw [totalAdd,totalAdd,totalAdd] at eq
  unfold prism sheet;omega
private theorem money (a b : Fin 10) (eq : a.val+b.val=9) (lo : 201≤price a.val+price b.val) :
    (a.val=4 ∧ b.val=5) ∨ (a.val=5 ∧ b.val=4) := by decide +revert +kernel

/-- The two small capacity assumptions refer to individual physical prisms.
    The local certificate bundle computes their universal upper envelopes. -/
theorem equality (g : Full62.Graph) (h i j : Axis) (ne : distinct h i j) (b : Bool)
    (lights : ∀d∈axes5 h i j,Physical66.direction g d=85)
    (q5 : ∀ a l,sheet g h i j (!b) a l≤56)
    (q6p : ∀ a,prism g h i j b a≤price (regionH g h i j b a))
    (nine : holes g h i j b=9) :
    (∃a, regionH g h i j b a=4 ∧ regionH g h i j b (!a)=5 ∧
          prism g h i j b a=100 ∧ prism g h i j b (!a)=101) ∧
    (∀ a l,sheet g h i j (!b) a l=56) := by
  let K:=axes5 h i j
  have totals:=Transfer63.totalLe K (fun _=>85) (fun d=>column g h i j d b+column g h i j d (!b))
    (fun d hd=>Nat.le_of_eq ((lights d hd).symm.trans (parts g h i j d b ne hd).1.symm))
  rw [totalConst,size h i j ne,totalAdd] at totals
  change 5*85≤plane g h i j b+plane g h i j (!b) at totals
  rw [splitPlane _ _ _ _ ne b,splitPlane _ _ _ _ ne (!b)] at totals
  have h0:=q5 false false;have h1:=q5 false true;have h2:=q5 true false;have h3:=q5 true true
  have u0:=q6p false;have u1:=q6p true
  have sum:=partition (base h i j b) i (hole g h)
  change regionH g h i j b false+regionH g h i j b true=holes g h i j b at sum
  rw [nine] at sum
  have lo : 201 ≤ price (regionH g h i j b false)+price (regionH g h i j b true) := by
    unfold prism at totals u0 u1;omega
  have casesH:=money ⟨regionH g h i j b false,by omega⟩ ⟨regionH g h i j b true,by omega⟩ sum lo
  have p4:price 4=100:=by decide
  have p5:price 5=101:=by decide
  rcases casesH with ⟨v,w⟩|⟨v,w⟩ <;> dsimp only at v w <;> rw [v] at u0 <;> rw [w] at u1
  · rw [p4] at u0;rw [p5] at u1
    constructor
    · refine ⟨false,v,w,?_,?_⟩ <;> (try simp only [Bool.not_false]) <;> unfold prism at * <;> omega
    · intro a l;cases a <;> cases l <;> unfold prism at * <;> omega
  · rw [p5] at u0;rw [p4] at u1
    constructor
    · refine ⟨true,w,v,?_,?_⟩ <;> (try simp only [Bool.not_true]) <;> unfold prism at * <;> omega
    · intro a l;cases a <;> cases l <;> unfold prism at * <;> omega
#print axioms equality
#print axioms cut
end Parity68
