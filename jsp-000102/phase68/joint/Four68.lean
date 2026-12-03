import Slots68
namespace Four68
open Shore67 Facet67
open Transfer63 (tot permTotal flatTotal totalAdd totalConst totalLe)
set_option maxHeartbeats 2000000
set_option maxRecDepth 16000

abbrev A := Fin 6
abbrev Slot := V × A
def axes (u v : A) : List A := (List.finRange 6).filter (fun a => a != u && a != v)
def tag (u v : A) (x : V) : Fin 4 :=
  ⟨((x.val.testBit u.val).toNat+2*(x.val.testBit v.val).toNat)%4, by omega⟩
def pts (u v : A) (p : Fin 4) := (List.finRange 64).filter (fun x=>tag u v x==p)
def slots (u v : A) : List Slot := (axes u v).flatMap fun a=>(sites 0).map (fun x=>(x,a))
def cell (u v : A) (p : Fin 4) := (slots u v).filter (fun z=>tag u v z.1==p)
def copies (G : Layers) (z : Slot) :=
  ((G false z.1).val.testBit z.2.val).toNat + ((G true z.1).val.testBit z.2.val).toNat
def h (H : V→Bool) (u v : A) (p : Fin 4) := tot (pts u v p) (fun x=>(H x).toNat)
def e (G : Layers) (u v : A) (p : Fin 4) := tot (cell u v p) (copies G)
def four (G : Layers) (u v : A) := tot (slots u v) (copies G)

/-- Each cube is in four horizontal directions and the heavy direction.
    These are precisely the two external Q5 catalogue facts applied to the
    actual induced cells. The missing vertical edges are counted by h. -/
structure FiveFacts (G : Layers) (H : V→Bool) (u v : A) : Prop where
  upper : ∀ p, e G u v p + (16-h H u v p) ≤ 56
  odd : ∀ p, h H u v p = 3 → e G u v p + (16-h H u v p) ≤ 55

private theorem splitS (u v : A) :
    ((List.finRange 4).flatMap (cell u v)).Perm (slots u v) := by native_decide +revert
private theorem splitP (u v : A) :
    ((List.finRange 4).flatMap (pts u v)).Perm (List.finRange 64) := by native_decide +revert
private theorem pairEnds (u v : A) (ne : u≠v) (p : Fin 4) :
    ((cell u v p).flatMap (fun z=>[z.1,Tripod67.step z.1 z.2])).Perm
       ((pts u v p).flatMap (fun x=>[x,x,x,x])) := by native_decide +revert
private theorem size (u v : A) (ne : u≠v) (p : Fin 4) :
    (cell u v p).length=32 ∧ (pts u v p).length=16 ∧ (axes u v).length=4 := by
  native_decide +revert
private theorem bits (xs : List α) (f : α→Bool) :
    tot xs (fun x=>(f x).toNat) = (xs.filter f).length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases hx:f x <;> simp [tot,hx,Bool.toNat] at * <;> omega

private theorem charge (G : Layers) (H : V→Bool) (ok : Tripod67.VerticalClean G H) (z : Slot) :
    copies G z ≤ 1+((H z.1).toNat+(H (Tripod67.step z.1 z.2)).toNat) := by
  have hh:=ok z.1 z.2
  cases ha : H z.1 <;> cases hb : H (Tripod67.step z.1 z.2) <;>
    cases hc : (G false z.1).val.testBit z.2.val <;> cases hd : (G true z.1).val.testBit z.2.val <;>
    simp_all [copies]

theorem physicalCell (G : Layers) (H : V→Bool) (u v : A) (ne : u≠v) (p : Fin 4)
    (ok : Tripod67.VerticalClean G H) : e G u v p ≤ 32+4*h H u v p := by
  let f := fun x : V => (H x).toNat
  have endCharge := permTotal _ _ (pairEnds u v ne p) f
  rw [flatTotal,flatTotal] at endCharge
  have sides (x : V) : tot [x,x,x,x] f = 4*f x := by
    simp only [tot,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil];omega
  simp only [sides, Transfer63.totalMul] at endCharge
  have pair (z : Slot) : tot [z.1,Tripod67.step z.1 z.2] f = f z.1 + f (Tripod67.step z.1 z.2) := by simp [tot]
  simp only [pair] at endCharge
  have p0 := totalLe (cell u v p) _ _ (fun z _=>charge G H ok z)
  rw [totalAdd,totalConst,(size u v ne p).1] at p0
  change _ ≤ _ + tot (cell u v p) (fun z=> f z.1+f (Tripod67.step z.1 z.2)) at p0
  rw [endCharge] at p0
  simpa [e,h,f] using p0

theorem affineCell (G : Layers) (H : V→Bool) (u v : A) (ne : u≠v) (p : Fin 4)
    (ok : Tripod67.VerticalClean G H) (q : FiveFacts G H u v) : e G u v p ≤ 36+2*h H u v p := by
  have x:=physicalCell G H u v ne p ok
  have y:=q.upper p
  have z:=q.odd p
  omega

theorem localFour (G : Layers) (H : V→Bool) (u v : A) (ne : u≠v)
    (ok : Tripod67.VerticalClean G H) (q : FiveFacts G H u v) :
    four G u v ≤ 144+2*Measure67.holes H := by
  have ps:=permTotal _ _ (splitS u v) (copies G)
  have ph:=permTotal _ _ (splitP u v) (fun x=>(H x).toNat)
  rw [flatTotal] at ps ph
  have agg:=totalLe (List.finRange 4) _ _ (fun p _=>affineCell G H u v ne p ok q)
  rw [totalAdd,totalConst,Transfer63.totalMul] at agg
  change tot (List.finRange 4) (e G u v) = four G u v at ps
  change tot (List.finRange 4) (h H u v) = _ at ph
  rw [bits] at ph
  simpa [←ps,←ph,Measure67.holes] using agg

private theorem asColumns (G : Layers) (u v : A) :
    four G u v = tot (axes u v) (fun a=>Slots68.halfColumn G a) := by
  unfold four slots;rw [flatTotal]
  apply congrArg (tot (axes u v)); funext a
  change (((sites 0).map (fun x=>(x,a))).map (copies G)).sum=_
  simp only [List.map_map,Function.comp_def,copies,Slots68.halfColumn,Columns67.column]
  exact Columns67.sumAdd _ _ _

theorem physical174 (g : Full62.Graph) (sq : Full62.free g) (s : Bool) (u v : A) (ne : u≠v)
    (holes : Measure67.holes (Address67.holes g s)=11)
    (lights : ∀k : A,Physical66.direction g (Address67.axis k)=85)
    (facts : FiveFacts (Address67.layers g s) (Address67.holes g s) u v) :
    174 ≤ four (Address67.layers g (!s)) u v := by
  have bound:= localFour _ _ u v ne (Address67.verticalClean g sq s) facts
  rw [holes] at bound
  have each (k : A) : Slots68.halfColumn (Address67.layers g s) k +
        Slots68.halfColumn (Address67.layers g (!s)) k=85 := by
    have c:=(Address67.direction_eq g k).trans (lights k)
    unfold Slots68.halfColumn Columns67.direction at *
    cases s <;> simp only [Bool.not_true,Bool.not_false] at * <;> omega
  have eq : tot (axes u v) (fun k=>Slots68.halfColumn (Address67.layers g s) k+
      Slots68.halfColumn (Address67.layers g (!s)) k)=340 := by
    rw [show (fun k=>Slots68.halfColumn (Address67.layers g s) k+
      Slots68.halfColumn (Address67.layers g (!s)) k)=(fun _=>85) from funext each,
      totalConst,(size u v ne 0).2.2]
  rw [totalAdd,←asColumns,←asColumns] at eq
  omega

#print axioms physicalCell
#print axioms localFour
#print axioms physical174
end Four68

