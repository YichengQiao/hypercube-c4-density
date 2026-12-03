import PriceData64
import Triple63
namespace PhysicalPrice64
open Full62 Lift62 Parity63 Matching64 PriceData64
set_option maxRecDepth 40000
set_option maxHeartbeats 12000000
def theRoots : List Nat:=[0,15,51]
def armCode (v : Axis→Bool) := total axes (fun i=>if v i then 2^i.val else 0)
def asBits (m : Nat) (i : Axis) := m.testBit i.val
private def vals (a b c d e f g h : Bool) (i : Axis):=[a,b,c,d,e,f,g,h][i.val]!
theorem encode (v : Axis→Bool) : armCode v<256 ∧ asBits (armCode v)=v := by
  have tbl (a b c d e f g h : Bool) : armCode (vals a b c d e f g h)<256 ∧
      ∀ i:Axis,asBits (armCode (vals a b c d e f g h)) i=vals a b c d e f g h i := by decide +revert +kernel
  have cases' (i : Axis) : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7:=by decide +revert +kernel
  have eq:v=vals (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7):=by
    funext i;rcases cases' i with h|h|h|h|h|h|h|h <;> subst i <;> rfl
  rw [eq]
  have q:=tbl (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7)
  exact ⟨q.1,funext q.2⟩

def common (v : Axis→Bool) := (v 6).toNat+(v 7).toNat
def priceD (d : Nat) := degreePrices[d]?.getD 0
def active (r : Row) (x : Nat) := if r.kind=0 then (x &&& (255^^^r.dims))==r.base
  else (x.testBit r.i.val==r.a) && (x.testBit r.j.val==r.b)
def armFull (r : Row) (v : Axis→Bool) := axes.all (fun i=> !(r.dims.testBit i.val) || v i)
def localTerm (r : Row) (v : Axis→Bool) :=
  if r.kind=0 then (armFull r v).toNat else
  let d:=localDegree v (r.i,r.j)
  if r.kind=1 then c3 d+2-isFull d-2*low d else 2*c3 d+isFull d+1-low d
def charge (r : Row) (x : Nat) (v : Axis→Bool) := if active r x then localTerm r v else 0
def ceiling (x : Nat) := ceilings[x]?.getD 0
def site (x : Nat) (v : Axis→Bool) :=
  10000000+priceD (degree v)+credit*common v ≤ ceiling x+total rows (fun r=>r.weight*charge r x v)
private instance (x : Nat) (v : Axis→Bool) : Decidable (site x v) := by unfold site;infer_instance
def feasible (x : Nat) (v : Axis→Bool) : Bool :=
  (if theRoots.contains x then axes.all v else decide (degree v=4 ∨ degree v=5 ∨ degree v=6)) &&
    pairs.all (fun p=> !(theRoots.contains (step (step x p.1) p.2) && v p.1 && v p.2))
private theorem finiteTable : (shore false).all (fun x=>(List.range 256).all
    (fun m=> !(feasible x (asBits m)) || decide (site x (asBits m))))=true := by native_decide

theorem noOpposite (g : Graph) (sq : free g) (x : Nat) (hx : x<256) (i j : Axis) (ne : i≠j)
    (a : on g x i=true) (b : on g x j=true) (c : on g (step (step x i) j) i=true)
    (d : on g (step (step x i) j) j=true) : False := by
  have eq : step (step x j) i=step (step x i) j:=by simp only [step,Nat.xor_assoc];rw [Nat.xor_comm (2^j.val) (2^i.val)]
  have c':on g (step x j) i=true:=by rw [←same g (step x j) i,eq];exact c
  have d':on g (step x i) j=true:=(same g (step x i) j) ▸ d
  exact sq x hx i j ne ⟨a,b,d',c'⟩

theorem siteActual (g : Graph) (sq : free g) (rs : Triple63.roots g false=theRoots)
    (ds : ∀x∈shore false,deg g x=4 ∨ deg g x=5 ∨ deg g x=6 ∨ deg g x=8)
    (x : Nat) (hx : x∈shore false) : site x (on g x) := by
  have yes (y : Nat) (hy : y∈theRoots) : complete g y=true:=
    (List.mem_filter.mp (show y∈Triple63.roots g false from rs ▸ hy)).2
  have fullEdge (y : Nat) (hy : y∈theRoots) (i : Axis) : on g y i=true :=
    List.all_eq_true.mp (yes y hy) i (by decide +revert +kernel)
  have ok : feasible x (on g x)=true := by
    apply Bool.and_eq_true_iff.mpr;constructor
    · by_cases root:theRoots.contains x
      · simpa only [root,if_true] using yes x (List.contains_iff_mem.mp root)
      · have not8 : deg g x≠8:=by
          intro e;have f:complete g x=true:=(full_iff_degree_eight g x).mpr e
          have mem:x∈Triple63.roots g false:=List.mem_filter.mpr ⟨hx,f⟩
          rw [rs] at mem;exact root (List.contains_iff_mem.mpr mem)
        have real:=ds x hx
        have small : degree (on g x)=4 ∨ degree (on g x)=5 ∨ degree (on g x)=6:=by
          change deg g x=4 ∨ deg g x=5 ∨ deg g x=6;omega
        simp only [if_neg root,decide_eq_true_eq];exact small
    · apply List.all_eq_true.mpr
      intro p hp
      have ne:p.1≠p.2:=by
        have z (q : Pair) (hq:q∈pairs):q.1≠q.2:=by decide +revert +kernel
        exact z p hp
      by_cases bad:theRoots.contains (step (step x p.1) p.2) && on g x p.1 && on g x p.2
      · obtain ⟨rootl,r⟩:=Bool.and_eq_true_iff.mp bad
        obtain ⟨root,l⟩:=Bool.and_eq_true_iff.mp rootl
        have w:=List.contains_iff_mem.mp root
        exact False.elim (noOpposite g sq x (List.mem_range.mp (List.mem_filter.mp hx).1) _ _ ne l r (fullEdge _ w _) (fullEdge _ w _))
      · cases h : (theRoots.contains (step (step x p.1) p.2) && on g x p.1 && on g x p.2) with
        |false=>rfl
        |true=>exact False.elim (bad h)
  have m:=encode (on g x)
  have q:=List.all_eq_true.mp (List.all_eq_true.mp finiteTable x hx) (armCode (on g x)) (List.mem_range.mpr m.1)
  rw [m.2,ok] at q
  simpa using q

def commonEdges (g : Graph) := total (shore false) (fun x=>common (on g x))
def rowValid (g : Graph) (r : Row) := total (shore false) (fun x=>charge r x (on g x)) ≤ r.upper
theorem aggregate (g : Graph) (sq : free g) (rs : Triple63.roots g false=theRoots)
    (ds : ∀x∈shore false,deg g x=4 ∨ deg g x=5 ∨ deg g x=6 ∨ deg g x=8)
    (h4 : hist g false 4=1) (h5 : hist g false 5=89) (h6 : hist g false 6=35) (h8 : hist g false 8=3)
    (caps : ∀r∈rows,rowValid g r) : 2603*commonEdges g≤441705 := by
  have sum:=totalLe (shore false) _ _ (fun x hx=>siteActual g sq rs ds x hx)
  change total (shore false) (fun x=>10000000+priceD (deg g x)+credit*common (on g x)) ≤
    total (shore false) (fun x=>ceiling x+total rows (fun r=>r.weight*charge r x (on g x))) at sum
  rw [add,add,scale,const,add,swapTotals] at sum
  have rowPrice:=totalLe rows (fun r=>total (shore false) (fun x=>r.weight*charge r x (on g x))) (fun r=>r.weight*r.upper)
    (by intro r hr;dsimp only;rw [scale];exact Nat.mul_le_mul_left _ (caps r hr))
  have hh:=totalCong (shore false) (fun x=>priceD (deg g x))
    (fun x=>priceD 4*(decide (deg g x=4)).toNat+priceD 5*(decide (deg g x=5)).toNat+
      priceD 6*(decide (deg g x=6)).toNat+priceD 8*(decide (deg g x=8)).toNat)
    (by intro x hx;dsimp only;rcases ds x hx with z|z|z|z <;> rw [z] <;> simp)
  rw [add,add,add,scale,scale,scale,scale] at hh
  change _=priceD 4*hist g false 4+priceD 5*hist g false 5+priceD 6*hist g false 6+priceD 8*hist g false 8 at hh
  rw [h4,h5,h6,h8] at hh
  have constants:(shore false).length=128 ∧ total (shore false) ceiling+total rows (fun r=>r.weight*r.upper)=
      128*10000000+priceD 4+89*priceD 5+35*priceD 6+3*priceD 8+441705 ∧ credit=2603 := by decide +kernel
  change _ + credit*commonEdges g≤ _ at sum
  rw [constants.1,constants.2.2,hh] at sum
  omega
#print axioms siteActual
#print axioms aggregate
end PhysicalPrice64
