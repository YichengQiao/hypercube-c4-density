import Std
namespace Centered67
set_option maxHeartbeats 5000000
set_option maxRecDepth 10000

abbrev Graph := List Nat
abbrev Vertex := Fin 64
abbrev Axis := Fin 6
def slot (v : Vertex) (i : Axis) : Nat :=
  let s:=2^i.val
  v.val % s + (v.val / (2*s))*s
def on (g : Graph) (v : Vertex) (i : Axis) : Bool := (g.getD i.val 0).testBit (slot v i)
def Full (g : Graph) (v : Vertex) : Prop := ∀i : Axis,on g v i=true
def edgeCount (g : Graph) : Nat :=
  ((List.finRange 6).map fun i=>((List.finRange 64).filter fun v=>!v.val.testBit i.val && on g v i).length).sum
def flip (v : Vertex) (i : Axis) : Vertex := ⟨(v.val^^^(2^i.val))%64,Nat.mod_lt _ (by decide)⟩
def squareFree (g : Graph) : Bool := (List.finRange 64).all fun v=>
  (List.finRange 6).all fun i=>(List.finRange 6).all fun j=>
    !(decide (i<j) && on g v i && on g v j && on g (flip v j) i && on g (flip v i) j)
def noFull (g : Graph) : Bool :=
  (List.finRange 64).all fun v=> !((List.finRange 6).all fun i=>on g v i)

def parse (s : String) : List Graph :=
  (((s.splitOn "\n").filter (·!="")).map fun l=>(l.splitOn " ").map String.toNat!)
def atlas : List Graph := parse (include_str "q6.txt")
def witness : Graph := [1860815286,4219291618,934402942,3602804729,3917397719,4020848639]

/-- Physical local tests on each of the 12114+122 actual representatives. -/
theorem table : atlas.length=12236 ∧ atlas.all noFull=true := by native_decide

theorem noFullAt (g : Graph) (mem : g∈atlas) (v : Vertex) : ¬Full g v := by
  have g0:= List.all_eq_true.mp table.2 g mem
  have mem64 (x : Vertex) : x∈List.finRange 64 :=by decide +revert +kernel
  have h:= List.all_eq_true.mp g0 v (mem64 v)
  intro all
  have f:((List.finRange 6).all fun i=>on g v i)=true :=List.all_eq_true.mpr (fun i _=>all i)
  simp [f] at h

/-- A labelled change of cube coordinates transports selected half-edges and their endpoints. -/
structure Chart (g h : Graph) where
  vertex : Vertex→Vertex
  axis : Axis→Axis
  completeAxis : ∀j,∃i,axis i=j
  cube : ∀x i,vertex (flip x i)=flip (vertex x) (axis i)
  edge : ∀x i,on g x i=on h (vertex x) (axis i)

theorem noFullImage (g h : Graph) (c : Chart g h) (mem : h∈atlas) (x : Vertex) : ¬Full g x := by
  intro f;apply noFullAt h mem (c.vertex x);intro j
  obtain ⟨i,eq⟩:=c.completeAxis j
  rw [←eq,←c.edge];exact f i

theorem upper (g : Graph) (x : Vertex) (atRoot : Full g x)
    (smallCubeBound : edgeCount g≤132)
    (highAtlas : 131≤edgeCount g→edgeCount g≤132→∃h∈atlas,Nonempty (Chart g h)) : edgeCount g ≤130 := by
  by_cases high:131≤edgeCount g
  · obtain ⟨h,mem,⟨c⟩⟩:=highAtlas high smallCubeBound
    exact False.elim ((noFullImage g h c mem x) atRoot)
  · omega

theorem construction : edgeCount witness=130 ∧ squareFree witness=true ∧ Full witness 16 := by
  unfold Full
  decide +kernel

#print axioms table
#print axioms noFullImage
#print axioms upper
#print axioms construction
end Centered67

