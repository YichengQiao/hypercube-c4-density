import Layer67
import Physical66

namespace Address67
open Shore67 Facet67
set_option maxHeartbeats 6000000
set_option maxRecDepth 20000

abbrev D := Fin 6
def axis7 (i : D) : Geometry66.I := ⟨i.val,by omega⟩
def axis (i : D) : Full62.Axis := Physical66.ambient (axis7 i)
def base (s : Bool) (x : V) := x.val + 64*s.toNat
def vertex (s l : Bool) (x : V) := Physical66.lift (base s x) l
def restrictMask (m : Geometry66.W) : V := ⟨m.val%64,by omega⟩
/-- Bit 6 is the facet normal, bit 7 is the heavy direction. -/
def layers (g : Full62.Graph) : Columns67.Four := fun s l x =>
  restrictMask (Physical66.board g l (base s x))
def holes (g : Full62.Graph) (s : Bool) (x : V) := Physical66.H g (base s x)

private theorem bitRestriction (m : Geometry66.W) (i : D) :
    (restrictMask m).val.testBit i.val=m.val.testBit i.val := by native_decide +revert
theorem readEdge (g : Full62.Graph) (s l : Bool) (x : V) (i : D) :
    ((layers g s l x).val.testBit i.val) = Full62.on g (vertex s l x) (axis i) := by
  exact (bitRestriction _ _).trans (Physical66.encoded
    (fun k => Full62.on g (vertex s l x) (Physical66.ambient k)) (axis7 i))
private theorem fromBoard (g : Full62.Graph) (s l : Bool) (x : V) (i : D) :
    (layers g s l x).val.testBit i.val = Geometry66.atE (Physical66.board g) l (base s x) (axis7 i) :=
  bitRestriction _ _
private theorem member (s : Bool) (x : V) : base s x ∈ Geometry66.V := by native_decide +revert
private theorem stepComm (s : Bool) (x : V) (i : D) :
    base s (Tripod67.step x i) = Geometry66.flip (base s x) (axis7 i) := by native_decide +revert

theorem consistent (g : Full62.Graph) (sq : Full62.free g) (s : Bool) :
    Tripod67.Consistent (layers g s) := by
  intro l x i
  rw [fromBoard,fromBoard,stepComm]
  exact (Physical66.physical g sq).symm l (base s x) (member s x) (axis7 i)

private def active (m : V) := (List.finRange 6).filter (fun i => m.val.testBit i.val)
private theorem verifyTwo (m : V) (h : wt m.val=2) :
    (active m).headD 0 ≠ ((active m).drop 1).headD 0 ∧
    m.val=2^((active m).headD 0).val+2^(((active m).drop 1).headD 0).val := by native_decide +revert
private theorem twoBits (m : V) (h : wt m.val=2) :
    ∃ i j : D,i≠j ∧ m.val=2^i.val+2^j.val :=
  ⟨_,_,verifyTwo m h⟩
private theorem diffFits (x y : V) : dx x y <64 := by native_decide +revert
private theorem opposite (s : Bool) (x y : V) (i j : D) (ij : i≠j)
    (diff : dx x y=2^i.val+2^j.val) :
    Geometry66.opp (base s x) (axis7 i) (axis7 j)=base s y := by native_decide +revert
private theorem bitsOn (m : V) (i j : D) (ij : i≠j)
    (both : m.val &&& (2^i.val+2^j.val) = (2^i.val+2^j.val)) :
    m.val.testBit i.val=true ∧ m.val.testBit j.val=true := by native_decide +revert
theorem horizontalClean (g : Full62.Graph) (sq : Full62.free g) (s l : Bool) :
    SquareFree (layers g s l) := by
  intro x y dist both
  obtain ⟨i,j,ij,eq⟩ := twoBits ⟨dx x y,diffFits x y⟩ dist
  change dx x y=2^i.val+2^j.val at eq
  rw [eq] at both
  obtain ⟨a,b⟩:=bitsOn _ _ _ ij both.1
  obtain ⟨c,d⟩:=bitsOn _ _ _ ij both.2
  simp only [fromBoard] at a b c d
  have bad := (Physical66.physical g sq).square l (base s x) (member s x) (axis7 i) (axis7 j)
    (fun e => ij (Fin.ext (congrArg (fun k : Geometry66.I => k.val) e)))
  rw [opposite s x y i j ij eq] at bad
  exact bad ⟨a,b,c,d⟩
theorem verticalClean (g : Full62.Graph) (sq : Full62.free g) (s : Bool) :
    Tripod67.VerticalClean (layers g s) (holes g s) := by
  intro x i hx hn h
  obtain ⟨a,b⟩:=h
  simp only [fromBoard] at a b
  change Physical66.H g (base s (Tripod67.step x i))=false at hn
  rw [stepComm] at hn
  exact (Physical66.physical g sq).vertical _ (member s x) (axis7 i) ⟨a,b,hx,hn⟩

private def tally (g : Full62.Graph) (es : List Nat) := (es.map (fun e => (g e).toNat)).sum
private def parityAddresses (s l : Bool) (i : D) :=
  (sites 0).map (fun x => Full62.addr (vertex s l x) (axis i))
private def fourAddresses (i : D) :=
  parityAddresses false false i ++ parityAddresses false true i ++
  parityAddresses true false i ++ parityAddresses true true i
private def ordinaryAddresses (i : D) :=
  ((List.range 256).filter (fun x => !x.testBit i.val)).map (fun x => Full62.addr x (axis i))
private theorem allAddresses (i : D) : (fourAddresses i).Perm (ordinaryAddresses i) := by
  native_decide +revert
private theorem tallyPerm (g : Full62.Graph) {a b : List Nat} (h : a.Perm b) :
    tally g a=tally g b := by
  induction h with
  | nil => rfl
  | cons x _ ih => exact congrArg (fun n => (g x).toNat+n) ih
  | swap x y xs => change (g y).toNat+((g x).toNat+_)=(g x).toNat+((g y).toNat+_);omega
  | trans _ _ ih1 ih2 => exact ih1.trans ih2
private theorem plus (g : Full62.Graph) (a b : List Nat) : tally g (a++b)=tally g a+tally g b := by
  induction a with
  | nil => simp [tally]
  | cons e a ih => simp only [tally,List.cons_append,List.map_cons,List.sum_cons] at ih ⊢;omega
private theorem columnRead (g : Full62.Graph) (s l : Bool) (i : D) :
    Columns67.column (layers g s l) i=tally g (parityAddresses s l i) := by
  simp only [Columns67.column,Columns67.sumOn,readEdge,parityAddresses,tally,List.map_map,
    Function.comp_def,Full62.on]

/-- Independent enumeration of the physical address multiset for each low column. -/
theorem direction_eq (g : Full62.Graph) (i : D) :
    Columns67.direction (layers g) i = Physical66.direction g (axis i) := by
  have p := tallyPerm g (allAddresses i)
  simp only [fourAddresses,plus] at p
  simpa only [Columns67.direction,columnRead,Physical66.direction,Transfer63.tot,ordinaryAddresses,
    tally,List.map_map,Function.comp_def,Full62.on,axis,Physical66.ambient,axis7] using p

theorem profileA (g : Full62.Graph) (sq : Full62.free g)
    (lights : ∀ i : D, Physical66.direction g (axis i)=85)
    (q6 : ∀ s l, Columns67.edgeCount (layers g s l) ≤ 132)
    (zhou : ∀ s l b, Measure67.sumP (layers g s) (shore l b) ≤ 792) (s : Bool) :
    11 ≤ Measure67.holes (holes g s) :=
  Layer67.profileA (layers g) (holes g) s (consistent g sq) (horizontalClean g sq)
    (verticalClean g sq) (fun i => (direction_eq g i).trans (lights i)) q6 zhou

private theorem countBits (xs : List α) (f : α → Bool) :
    (xs.filter f).length = Transfer63.tot xs (fun x => (f x).toNat) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases hx : f x <;> simp [Transfer63.tot,hx,Bool.toNat] at * <;> omega
private theorem unitHalf (s : Bool) :
    Geometry66.half 64 s = (List.finRange 64).map (base s) := by native_decide +revert

/-- The hole count agrees with the old character statistic for the unit normal e6. -/
theorem holes_eq (g : Full62.Graph) (s : Bool) :
    Measure67.holes (holes g s)=Character66.holes (Physical66.H g) 64 s := by
  simp [Measure67.holes, countBits, Character66.holes, unitHalf, Transfer63.tot,
    holes, List.map_map,Function.comp_def]

theorem physicalCharacter (g : Full62.Graph) (sq : Full62.free g)
    (lights : ∀ i : D, Physical66.direction g (axis i)=85)
    (q6 : ∀ s l, Columns67.edgeCount (layers g s l) ≤ 132)
    (zhou : ∀ s l b, Measure67.sumP (layers g s) (shore l b) ≤ 792) (s : Bool) :
    11 ≤ Character66.holes (Physical66.H g) 64 s :=
  (holes_eq g s) ▸ profileA g sq lights q6 zhou s

#print axioms readEdge
#print axioms consistent
#print axioms horizontalClean
#print axioms verticalClean
#print axioms direction_eq
#print axioms profileA
#print axioms physicalCharacter
end Address67
