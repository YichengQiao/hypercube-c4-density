import Transfer63
namespace Geometry66
open Transfer63
set_option maxHeartbeats 18000000
set_option maxRecDepth 30000

abbrev I := Fin 7
abbrev W := Fin 128
abbrev Triple := I × I × I
abbrev Layers := Bool → Nat → W
def V := List.range 128
def axes := List.finRange 7
def support (a : W) := axes.filter (fun i=>a.val.testBit i.val)
def rank (a : W) := (support a).length
def side (a : W) (x : Nat) := ((support a).filter (fun i=>x.testBit i.val)).length%2==1
def half (a : W) (b : Bool) := V.filter (fun x=>side a x==b)
def flip (x : Nat) (i : I) := x ^^^ 2^i.val
def atE (G : Layers) (l : Bool) (x : Nat) (i : I) := (G l x).val.testBit i.val
def ds (a w : W) := ((support a).filter (fun i=>w.val.testBit i.val)).length
def choose3 (n : Nat) := n*(n-1)*(n-2)/6
def triples (a : W) : List Triple := (support a).flatMap (fun i=>(support a).flatMap
  (fun j=>((support a).filter (fun k=>i<j && j<k)).map (fun k=>(i,j,k))))
def mark (w : W) (t : Triple) := w.val.testBit t.1.val && w.val.testBit t.2.1.val && w.val.testBit t.2.2.val
def opp (x : Nat) (i j : I) := flip (flip x i) j

/-- Endpoint consistency and the physical horizontal and vertical squares. H=true is an absent vertical edge. -/
structure Legal (G : Layers) (H : Nat→Bool) : Prop where
  symm : ∀l x, x∈V → ∀i, atE G l x i=atE G l (flip x i) i
  square : ∀l x, x∈V → ∀i j, i≠j → ¬ (atE G l x i=true ∧ atE G l x j=true ∧
                         atE G l (opp x i j) i=true ∧ atE G l (opp x i j) j=true)
  vertical : ∀x, x∈V → ∀i, ¬ (atE G false x i=true ∧ atE G true x i=true ∧ H x=false ∧ H (flip x i)=false)

theorem vertex (x : Nat) (hx : x∈V) : x<128 := List.mem_range.mp hx
private theorem flipClosedAux : ∀x : W, ∀i : I, flip x.val i∈V := by native_decide
theorem flipClosed (x : Nat) (hx : x∈V) (i : I) : flip x i∈V := flipClosedAux ⟨x,vertex x hx⟩ i
theorem sideSize (a : W) (b : Bool) (nz : a.val≠0) : (half a b).length=64 := by native_decide +revert
theorem slice (a : W) (b : Bool) (x : Nat) (hx : x∈half a b) : x∈V := (List.mem_filter.mp hx).1
private theorem swapAux : ∀a : W,∀b : Bool,∀i : I,
  ((half a b).map (fun x=>flip x i)).Perm (half a (b ^^ a.val.testBit i.val)) := by native_decide
theorem perm1 (a : W) (b : Bool) (i : I) (f : Nat→Nat) :
  tot (half a b) (fun x=>f (flip x i))=tot (half a (b ^^ a.val.testBit i.val)) f := by
  have z:=permTotal _ _ (swapAux a b i) f
  simpa only [tot,List.map_map,Function.comp_def] using z
theorem perm2 (a : W) (b : Bool) (i j : I) (hi : i∈support a) (hj : j∈support a) (f : Nat→Nat) :
    tot (half a b) (fun x=>f (opp x i j))=tot (half a b) f := by
  have x:=perm1 a b i (fun z=>f (flip z j))
  have y:=perm1 a (b ^^ a.val.testBit i.val) j f
  have z:=x.trans y
  have bi: a.val.testBit i.val=true := (List.mem_filter.mp hi).2
  have bj: a.val.testBit j.val=true := (List.mem_filter.mp hj).2
  simpa [opp,bi,bj] using z

private theorem configurations : ∀x : W,∀i j k : I,
  opp (opp x.val i j) j k=opp x.val i k ∧ opp (opp x.val i j) i k=opp x.val j k ∧
  opp (opp x.val i k) i j=opp x.val j k := by native_decide

private theorem member (a : W) (t : Triple) (ht : t∈triples a) :
    t.1∈support a ∧ t.2.1∈support a ∧ t.2.2∈support a ∧ t.1<t.2.1 ∧ t.2.1<t.2.2 := by
  obtain ⟨i,hi,j,hj,k,hk,eq⟩:=(by simpa only [triples,List.mem_flatMap,List.mem_map] using ht :
    ∃i∈support a,∃j∈support a,∃k∈(support a).filter (fun k=>i<j && j<k), (i,j,k)=t)
  subst t
  have h:= (List.mem_filter.mp hk).2
  simp at h
  exact ⟨hi,hj,(List.mem_filter.mp hk).1,h.1,h.2⟩

theorem priceOne (G : Layers) (H : Nat→Bool) (ok : Legal G H) (l : Bool)
    (a : W) (b : Bool) (nz : a.val≠0) (t : Triple) (ht : t∈triples a) :
    tot (half a b) (fun x=>(mark (G l x) t).toNat)≤16 := by
  obtain ⟨hi,hj,hk,ij,jk⟩:=member a t ht
  let i:=t.1;let j:=t.2.1;let k:=t.2.2
  let m:=fun x=>(mark (G l x) t).toNat
  have per (x : Nat) (hx : x∈half a b) :
      m x+m (opp x i j)+m (opp x i k)+m (opp x j k)≤1 := by
    have mem:=slice a b x hx
    have cfg:=configurations ⟨x,vertex x mem⟩ i j k
    have hits (y : Nat) (hy : mark (G l y) t=true) :
       atE G l y i=true ∧ atE G l y j=true ∧ atE G l y k=true := by
      simpa only [mark,atE,i,j,k,Bool.and_eq_true_iff,and_assoc] using hy
    have clash (y : Nat) (ym : y∈V) (s u : I) (ne : s≠u)
        (hs : ∀v,mark (G l v) t=true → atE G l v s=true)
        (hu : ∀v,mark (G l v) t=true → atE G l v u=true) :
        ¬(mark (G l y) t=true ∧ mark (G l (opp y s u)) t=true) :=
      fun ⟨h,h'⟩=>ok.square l y ym s u ne ⟨hs y h,hu y h,hs _ h',hu _ h'⟩
    have I' := fun v h=>(hits v h).1
    have J' := fun v h=>(hits v h).2.1
    have K' := fun v h=>(hits v h).2.2
    have a1:=clash x mem i j (Nat.ne_of_lt ij |> fun h n=>h (congrArg Fin.val n)) I' J'
    have a2:=clash x mem i k (fun n=>Nat.ne_of_lt (Nat.lt_trans ij jk) (congrArg Fin.val n)) I' K'
    have a3:=clash x mem j k (fun n=>Nat.ne_of_lt jk (congrArg Fin.val n)) J' K'
    have a4:=clash (opp x i j) (flipClosed _ (flipClosed _ mem i) j) j k
      (fun n=>Nat.ne_of_lt jk (congrArg Fin.val n)) J' K'
    have a5:=clash (opp x i j) (flipClosed _ (flipClosed _ mem i) j) i k
      (fun n=>Nat.ne_of_lt (Nat.lt_trans ij jk) (congrArg Fin.val n)) I' K'
    have a6:=clash (opp x i k) (flipClosed _ (flipClosed _ mem i) k) i j
      (fun n=>Nat.ne_of_lt ij (congrArg Fin.val n)) I' J'
    change opp (opp x i j) j k=_ ∧ opp (opp x i j) i k=_ ∧ opp (opp x i k) i j=_ at cfg
    rw [cfg.1] at a4;rw [cfg.2.1] at a5;rw [cfg.2.2] at a6
    dsimp only [m]
    cases e0:mark (G l x) t <;> cases e1:mark (G l (opp x i j)) t <;>
      cases e2:mark (G l (opp x i k)) t <;> cases e3:mark (G l (opp x j k)) t <;> simp_all
  have z:=totalLe (half a b) _ (fun _=>1) per
  repeat rw [totalAdd] at z
  rw [totalConst,sideSize a b nz,perm2 a b i j hi hj,perm2 a b i k hi hk,perm2 a b j k hj hk] at z
  change tot (half a b) m≤16
  omega

private theorem point (a w : W) : choose3 (ds a w)=tot (triples a) (fun t=>(mark w t).toNat) := by native_decide +revert
theorem degreeSum (a w : W) : ds a w=tot (support a) (fun i=>(w.val.testBit i.val).toNat) := by native_decide +revert
theorem starBound (G : Layers) (H : Nat→Bool) (ok : Legal G H) (l : Bool)
    (a : W) (b : Bool) (nz : a.val≠0) :
    tot (half a b) (fun x=>choose3 (ds a (G l x)))≤16*(triples a).length := by
  have eq:=congrArg List.sum (List.map_congr_left (l:=half a b) (fun x _=>point a (G l x)))
  change tot _ _=tot _ _ at eq
  rw [eq,totalSwap]
  have z:=totalLe (triples a) _ (fun _=>16) (fun t ht=>priceOne G H ok l a b nz t ht)
  rw [totalConst,Nat.mul_comm] at z
  exact z
#print axioms starBound
end Geometry66
