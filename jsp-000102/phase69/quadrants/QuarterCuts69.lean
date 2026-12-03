import Relabel67
namespace QuarterCuts69
open Full62
open Transfer63 (tot totalAdd totalConst)
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

/-- Lower endpoints in the chosen coordinate half of an arbitrary list. -/
def half (v : List Nat) (i : Axis) (s : Bool) :=
  v.filter (fun x=>x.testBit i.val == s)
def lows (d : Axis) := (List.range 256).filter (fun x=> !x.testBit d.val)
def loc (d i j : Axis) (s t : Bool) := half (half (lows d) i s) j t
def missing (g : Graph) (h : Axis) := fun x=> !(on g x h)
def holes (g : Graph) (h i j : Axis) (s t : Bool) :=
  ((loc h i j s t).filter (missing g h)).length
def marginal (g : Graph) (h i : Axis) (s : Bool) :=
  ((half (lows h) i s).filter (missing g h)).length
def others (h i j : Axis) := axes.filter (fun d=> d != h && d != i && d != j)
def column (g : Graph) (d i j : Axis) (s t : Bool) :=
  tot (loc d i j s t) (fun x=>(on g x d).toNat)
def horizontal (g : Graph) (h i j : Axis) (s t : Bool) :=
  tot (others h i j) (fun d=>column g d i j s t)
def cap (k : Nat) := [80,85,90,95,100,101,104,107,108,109,110,111][k]?.getD 112

private theorem splitSum (v : List Nat) (i : Axis) (s : Bool) (f : Nat→Nat) :
    tot (half v i s) f + tot (half v i (!s)) f=tot v f := by
  induction v with
  |nil=>rfl
  |cons x xs ih=>
    cases s <;> cases q:x.testBit i.val <;>
      simp [tot,half,List.filter_cons,q] at * <;> omega

private theorem splitHoles (v : List Nat) (j : Axis) (t : Bool) (p : Nat→Bool) :
    ((half v j t).filter p).length+((half v j (!t)).filter p).length=(v.filter p).length := by
  induction v with
  |nil=>rfl
  |cons x xs ih=>
    cases t <;> cases q:x.testBit j.val <;> cases z:p x <;>
       simp [half,List.filter_cons,q,z] at * <;>omega

theorem marginalEq (g : Graph) (h i : Axis) (s : Bool) :
    marginal g h i s=Relabel67.holeCount g h i s := by
  unfold marginal Relabel67.holeCount half lows Relabel67.addresses missing
  simp only [List.filter_filter,Bool.and_comm]

theorem row (g : Graph) (h i j : Axis) (s t : Bool) :
    holes g h i j s t+holes g h i j s (!t)=marginal g h i s :=
  splitHoles _ _ _ _
private theorem swap (h i j : Axis) (s t : Bool) : loc h i j s t=loc h j i t s := by
  simp only [loc,half,List.filter_filter,Bool.and_comm]
theorem col (g : Graph) (h i j : Axis) (s t : Bool) :
    holes g h i j s t+holes g h i j (!s) t=marginal g h j t := by
  unfold holes
  rw [swap h i j s t,swap h i j (!s) t]; exact splitHoles _ _ _ _

private theorem columns (g : Graph) (d i j : Axis) (s t : Bool) :
    (column g d i j s t + column g d i j s (!t))+
    (column g d i j (!s) t+column g d i j (!s) (!t))=Physical66.direction g d := by
  unfold column loc
  rw [splitSum,splitSum,splitSum];rfl

theorem total (g : Graph) (h i j : Axis) (s t : Bool) (ne : h≠i ∧ h≠j ∧ i≠j)
    (light : ∀d∈others h i j,Physical66.direction g d=85) :
    horizontal g h i j s t + horizontal g h i j s (!t) +
    (horizontal g h i j (!s) t+horizontal g h i j (!s) (!t))=425 := by
  have card (h i j : Axis) (ne : h≠i ∧ h≠j ∧ i≠j) : (others h i j).length=5 := by decide +revert +kernel
  let ds:=others h i j
  have e:=congrArg List.sum (List.map_congr_left (l:=ds) (fun d hd=>(columns g d i j s t).trans (light d hd)))
  change tot ds _=tot ds (fun _=>85) at e
  rw [totalAdd,totalAdd,totalAdd,totalConst,card h i j ne] at e
  exact e

private theorem maxCap (k : Nat) : cap k≤112 := by
  by_cases b:k<12
  · have v (x : Fin 12) : cap x.val≤112 := by decide +revert +kernel
    exact v ⟨k,b⟩
  · unfold cap
    rw [List.getElem?_eq_none (show ([80,85,90,95,100,101,104,107,108,109,110,111] : List Nat).length≤k from Nat.le_of_not_lt b)]
    decide
private theorem casesCap (k m : Fin 13) (h : k.val+m.val=12)
    (budget : 425≤cap k.val+cap m.val+cap m.val+112) :
    k.val=3 ∨ k.val=4 ∨ k.val=5 := by decide +revert +kernel

/-- For two twelve-hole sides, the overlap is three, four or five. The cap
    premise applies to the four actual induced six-cubes of this graph. -/
theorem twoTwelves (g : Graph) (h i j : Axis) (s t : Bool)
    (ne : h≠i ∧ h≠j ∧ i≠j) (light : ∀d∈others h i j,Physical66.direction g d=85)
    (bound : ∀a b,horizontal g h i j a b≤cap (holes g h i j a b))
    (first : marginal g h i s=12) (second : marginal g h j t=12) :
    holes g h i j s t=3 ∨ holes g h i j s t=4 ∨ holes g h i j s t=5 := by
  have r:=(row g h i j s t).trans first
  have c:=(col g h i j s t).trans second
  have eq : holes g h i j (!s) t = holes g h i j s (!t) := by omega
  have a:=bound s t;have b:=bound s (!t);have d:=bound (!s) t
  rw [eq] at d
  have e:=Nat.le_trans (bound (!s) (!t)) (maxCap _)
  have z:=total g h i j s t ne light
  have hk : holes g h i j s t < 13 := by omega
  have hm : holes g h i j s (!t) < 13 := by omega
  apply casesCap ⟨holes g h i j s t,hk⟩ ⟨holes g h i j s (!t),hm⟩ r
  change 425 ≤ cap (holes g h i j s t)+cap (holes g h i j s (!t))+cap (holes g h i j s (!t))+112
  omega

/-- A balanced twelve-hole side forces every other twelve-hole side out. -/
theorem uniqueTwelve (g : Graph) (h i j : Axis) (s t : Bool)
    (ne : h≠i ∧ h≠j ∧ i≠j) (light : ∀d∈others h i j,Physical66.direction g d=85)
    (bound : ∀a b,horizontal g h i j a b≤cap (holes g h i j a b))
    (first : marginal g h i s=12) (balanced : holes g h i j s t=6) :
    marginal g h j t≠12 := by
  intro other
  have v:=twoTwelves g h i j s t ne light bound first other
  omega

#print axioms marginalEq
#print axioms total
#print axioms twoTwelves
#print axioms uniqueTwelve
end QuarterCuts69
