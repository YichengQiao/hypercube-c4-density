import Std

namespace Quarter69
set_option maxRecDepth 12000

abbrev V := Fin 32
abbrev Axis := Fin 5
structure Graph where
  on : Bool → Axis → V → Bool
  cross : V → Bool

def up (x : V) (i : Axis) : V := ⟨(x.val + 2^i.val)%32,by omega⟩
def starts (i : Axis) := (List.finRange 32).filter (fun x=> !x.val.testBit i.val)
def Free (g : Graph) : Prop :=
  (∀ b : Bool, ∀ i j : Axis, ∀ x : V, i.val < j.val →
    x.val.testBit i.val=false → x.val.testBit j.val=false →
    ¬(g.on b i x=true ∧ g.on b j x=true ∧
      g.on b i (up x j)=true ∧ g.on b j (up x i)=true)) ∧
  (∀ i : Axis, ∀ x : V, x.val.testBit i.val=false →
    ¬(g.on false i x=true ∧ g.on true i x=true ∧ g.cross x=true ∧ g.cross (up x i)=true))

def sumOn (xs : List α) (f : α→Nat) := (xs.map f).sum
def half (g : Graph) (b : Bool) (i : Axis) := sumOn (starts i) fun x=>(g.on b i x).toNat
def layer (g : Graph) (b : Bool) := sumOn (List.finRange 5) (half g b)
def column (g : Graph) (i : Axis) := half g false i + half g true i
def horizontal (g : Graph) := layer g false + layer g true
def vertical (g : Graph) := sumOn (List.finRange 32) fun x=>(g.cross x).toNat
def holes (g : Graph) := sumOn (List.finRange 32) fun x=>(!g.cross x).toNat
def capacity (k : Nat) : Nat :=
  if k≤4 then 80+5*k else if k=5 then 101 else if k=6 then 104
  else if k≤12 then 100+k else 112

private theorem sumAdd (xs : List α) (f h : α→Nat) :
    sumOn xs (fun x=>f x+h x)=sumOn xs f+sumOn xs h := by
  induction xs with
  | nil=>rfl
  | cons _ _ ih=>simp only [sumOn,List.map_cons,List.sum_cons] at *;omega
private theorem sumLe (xs : List α) (f h : α→Nat) (p : ∀ x∈xs,f x≤h x) :
    sumOn xs f≤sumOn xs h := by
  induction xs with
  | nil=>exact Nat.le_refl _
  | cons x xs ih=>
    exact Nat.add_le_add (p x (by simp)) (ih (fun y hy=>p y (by simp [hy])))
private theorem sumConst (xs : List α) (c : Nat) :
    sumOn xs (fun _=>c)=xs.length*c := by
  induction xs with
  | nil=>simp [sumOn]
  | cons _ _ ih=>simp only [sumOn,List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul] at *;omega
private theorem permSum {xs ys : List α} (perm : xs.Perm ys) (f : α→Nat) :
    sumOn xs f=sumOn ys f := by
  induction perm with
  | nil=>rfl
  | cons _ _ ih=>simp only [sumOn,List.map_cons,List.sum_cons] at *;omega
  | swap=>simp only [sumOn,List.map_cons,List.sum_cons];omega
  | trans _ _ ih jh=>exact ih.trans jh
private theorem appendSum (xs ys : List Nat) : (xs++ys).sum=xs.sum+ys.sum := by
  induction xs with
  | nil=>simp
  | cons _ _ ih=>simp only [List.cons_append,List.sum_cons,ih];omega

theorem verticalPartition (g : Graph) : vertical g + holes g=32 := by
  unfold vertical holes
  rw [←sumAdd]
  have eq (x : V) : (g.cross x).toNat+(!g.cross x).toNat=1:= by cases g.cross x <;> decide
  simp only [eq,sumConst,List.length_finRange]

private theorem pairing (i : Axis) :
    ((starts i)++(starts i).map (fun x=>up x i)).Perm (List.finRange 32) ∧
    (starts i).length=16 := by decide +revert +kernel
theorem columnCap (g : Graph) (ok : Free g) (i : Axis) :
    column g i≤16+holes g := by
  have per (x : V) (hx : x ∈ starts i) :
      (g.on false i x).toNat+(g.on true i x).toNat ≤
      1+(!g.cross x).toNat+(!g.cross (up x i)).toNat := by
    have bit : x.val.testBit i.val=false := by
      simpa [starts] using (List.mem_filter.mp hx).2
    have no:=ok.2 i x bit
    cases h₁:g.on false i x <;> cases h₂:g.on true i x <;>
      cases h₃:g.cross x <;> cases h₄:g.cross (up x i) <;> simp_all
  have h:=sumLe (starts i) _ _ per
  rw [sumAdd,sumAdd,sumAdd,sumConst,(pairing i).2] at h
  have e:=permSum (pairing i).1 (fun x=>(!g.cross x).toNat)
  simp only [sumOn,List.map_append,List.map_map,Function.comp_def,appendSum] at e
  change sumOn (starts i) (fun x=>(!g.cross x).toNat) +
    sumOn (starts i) (fun x=>(!g.cross (up x i)).toNat) = holes g at e
  rw [←e]
  unfold column half
  rw [←Nat.add_assoc]
  exact h
theorem slotCap (g : Graph) (ok : Free g) : horizontal g≤80+5*holes g := by
  have h:=sumLe (List.finRange 5) (column g) (fun _=>16+holes g) (fun i _=>columnCap g ok i)
  unfold column at h
  rw [sumAdd,sumConst,List.length_finRange] at h
  unfold horizontal layer;omega

/-- External finite census results and the five-hole prism refutations. -/
structure UpperInputs : Prop where
  layer56 : ∀g, Free g → ∀b, layer g b≤56
  cube132 : ∀g, Free g → horizontal g + vertical g≤132
  highAxis : ∀g, Free g → 131≤horizontal g + vertical g → vertical g≤25
  fiveHole : ∀g, Free g → holes g=5 → horizontal g≤101

theorem upper (facts : UpperInputs) (g : Graph) (ok : Free g) :
    horizontal g≤capacity (holes g) := by
  have a:=slotCap g ok
  have b:=facts.cube132 g ok
  have c:=facts.highAxis g ok
  have d:=facts.fiveHole g ok
  have e:=verticalPartition g
  have f:=facts.layer56 g ok false
  have h:=facts.layer56 g ok true
  have t : horizontal g=layer g false+layer g true := rfl
  unfold capacity
  split <;> (first | omega | skip)
  split <;> (first | omega | skip)
  split <;> (first | omega | skip)
  split <;> omega

def blocks : Array (List String) :=
  (((include_str "graphs.edges").trim.splitOn "\n\n").map (fun b=>b.splitOn "\n")).toArray
def parse (s : String) : Option (Nat×Nat) := do
  match s.splitOn " " with
  | [a,b]=> return (←a.toNat?,←b.toNat?)
  | _=>none
def graphLists : Array (List (Nat×Nat)) := blocks.map (fun b=>(b.drop 1).filterMap parse)
def graphEdges (k : Fin 33) := graphLists[k.val]!
def legalEdge (e : Nat×Nat) : Bool :=
  decide (e.1<e.2 ∧ e.2<64) && (List.range 6).any (fun d=>(e.1 ^^^ e.2)==2^d)
def witness (k : Fin 33) : Graph where
  on b i x := (graphEdges k).contains (x.val+32*b.toNat,x.val+32*b.toNat+2^i.val)
  cross x := (graphEdges k).contains (x.val,x.val+32)

/-- Each original list parses in full, uses distinct unit edges and has its claimed lengths. -/
theorem endpoints (k : Fin 33) :
    blocks.size=33 ∧ (blocks[k.val]!).head?=some (toString k.val) ∧
    (blocks[k.val]!).length=(graphEdges k).length+1 ∧ (graphEdges k).Nodup ∧
    (graphEdges k).all legalEdge=true ∧
    (graphEdges k).length=horizontal (witness k)+vertical (witness k) := by native_decide +revert

theorem attains (k : Fin 33) :
    Free (witness k) ∧ holes (witness k)=k.val ∧ horizontal (witness k)=capacity k.val := by
  unfold Free; native_decide +revert

def endpointCount (k : Fin 33) (d : Nat) :=
  ((graphEdges k).filter (fun pair=>(pair.1 ^^^ pair.2)==2^d)).length
theorem columns (k : Fin 33) :
    (∀ i : Axis, column (witness k) i=endpointCount k i.val) ∧
    vertical (witness k)=endpointCount k 5 ∧ endpointCount k 5=32-k.val := by
  native_decide +revert

theorem exact (facts : UpperInputs) (k : Fin 33) :
    (∀g, Free g → holes g=k.val → horizontal g≤capacity k.val) ∧
    (∃g, Free g ∧ holes g=k.val ∧ horizontal g=capacity k.val) := by
  constructor
  · intro g ok h
    simpa [h] using upper facts g ok
  · exact ⟨witness k,attains k⟩

#print axioms slotCap
#print axioms upper
#print axioms endpoints
#print axioms attains
#print axioms columns
#print axioms exact
end Quarter69
