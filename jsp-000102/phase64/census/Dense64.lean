import Std

namespace Dense64

set_option maxHeartbeats 4000000

/-- The least direction reduces both six-cube census sizes to four pairs of layers. -/
theorem leastLayerWindow (e a b s : Nat) (size : e=131 ∨ e=132)
    (split : e=a+b+s) (least : 6*s≤e) (ordered : a≤b) (cap : b≤56) :
    (a=54 ∧ b=56) ∨ (a=55 ∧ b=55) ∨ (a=55 ∧ b=56) ∨ (a=56 ∧ b=56) := by
  omega

/-- The two dense sizes determine the cap for both horizontal layers together. -/
theorem projectionBound (horizontal holes n : Nat) (count : horizontal+32=n+holes)
    (cap : n≤132) (no132 : n≠132) (no131 : n≠131) :
    horizontal+32≤130+holes := by omega

/-- Each row of a 302-edge regular facet must meet all five exceptional bounds. -/
theorem equalityAt302 (dense other : List Nat) (five : dense.length=5)
    (nine : other.length=9) (d : ∀x∈dense,x≤132) (o : ∀x∈other,x≤128)
    (inc : dense.sum+other.sum=6*302) :
    (∀x∈dense,x=132) ∧ (∀x∈other,x=128) := by
  have bound (l : List Nat) (k : Nat) (h : ∀x∈l,x≤k) : l.sum≤l.length*k := by
    induction l with
    | nil => simp
    | cons x xs ih =>
      have a:=h x (by simp)
      have b:=ih (fun z hz=>h z (by simp [hz]))
      simp only [List.sum_cons,List.length_cons,Nat.succ_mul]
      omega
  have tight (l : List Nat) (k : Nat) (h : ∀x∈l,x≤k) (eq : l.sum=l.length*k) :
      ∀x∈l,x=k := by
    induction l with
    | nil => simp
    | cons x xs ih =>
      have ha:=h x (by simp)
      have hb : ∀z∈xs,z≤k := fun z hz=>h z (by simp [hz])
      have bb:=bound xs k hb
      simp only [List.sum_cons,List.length_cons,Nat.succ_mul] at eq
      have hx : x=k := by omega
      have tail := ih hb (by omega)
      intro y hy
      rcases List.mem_cons.mp hy with hy|hy
      · simpa [hy] using hx
      · exact tail y hy
  have a:=bound dense 132 d
  have b:=bound other 128 o
  rw [five] at a
  rw [nine] at b
  exact ⟨tight dense 132 d (by rw [five]; omega),tight other 128 o (by rw [nine]; omega)⟩

/-- Counts 38 and 50 rule out every translation interchanging the two halves. -/
def weight (m : Nat → Bool) := ((List.range 64).map (fun x=>(m x).toNat)).sum

private theorem translatePerm (t : Fin 64) :
    ((List.range 64).map (fun x=>x ^^^ t.val)).Perm (List.range 64) := by
  native_decide +revert

private theorem weightTranslate (m : Nat → Bool) (t : Fin 64) :
    weight (fun x=>m (x ^^^ t.val))=weight m := by
  have totals {l k : List Nat} (h : l.Perm k) : l.sum=k.sum := by
    induction h with
    | nil=>rfl
    | cons x h ih=>simp only [List.sum_cons,ih]
    | swap x y z=>simp only [List.sum_cons];omega
    | trans _ _ a b=>exact a.trans b
  have eq := (translatePerm t).map (fun x=>(m x).toNat)
  unfold weight
  simpa only [List.map_map,Function.comp_def] using totals eq

theorem noSwappedPeriod (low high : Nat → Bool) (a : weight low=38) (b : weight high=50)
    (t : Fin 64) : ¬ (∀x∈List.range 64,low x=high (x ^^^ t.val)) := by
  intro cp
  have z : weight low=weight (fun x=>high (x ^^^ t.val)) := by
    apply congrArg List.sum
    apply List.map_congr_left
    intro x hx
    exact congrArg Bool.toNat (cp x hx)
  rw [weightTranslate] at z
  omega

def rows : Array (Array Nat) := ((include_str "facet-words.txt").trim.splitOn "\n").toArray.map
  (fun s=>((s.splitOn " ").map String.toNat!).toArray)
def word (i j : Nat) := ((rows[i]?).getD #[])[j]?.getD 0
def atEdge (i x k : Nat) := (word i k).testBit ((x % 2^k) + ((x / 2^(k+1))*2^k))
def degrees (i : Nat) := (List.range 7).map (fun k=>((List.range 128).filter
  (fun x=> !x.testBit k && atEdge i x k)).length)
def faceSize (i j : Nat) (b : Bool) := ((List.range 7).map (fun k=>if k=j then 0 else
  ((List.range 128).filter (fun x=>(x.testBit j==b) && !x.testBit k && atEdge i x k)).length)).sum
def squareFree (i : Nat) := (List.range 7).all (fun k=>(List.range k).all (fun j=>
  (List.range 128).all (fun x=> !(atEdge i x k && atEdge i x j &&
    atEdge i (x ^^^ 2^k) j && atEdge i (x ^^^ 2^j) k))))
def period (i t : Nat) := (List.range 64).all (fun x=>(word i 6).testBit x == (word i 6).testBit (x^^^t))
def allFaces (i : Nat) := ((List.range 7).flatMap (fun k=>[faceSize i k false,faceSize i k true])).mergeSort

/-- Direct kernel-facing tests of every published physical seven-cube representative. -/
theorem physical20 : rows.size=20 ∧ ∀ i : Fin 20, squareFree i.val=true ∧
    degrees i.val=[42,42,42,46,46,46,38] ∧
    allFaces i.val=List.replicate 9 128 ++ List.replicate 5 132 := by native_decide

theorem survivingTranslations : ∀i : Fin 20, ∀t : Fin 64,
    period i.val t.val=true ↔ t.val=0 ∨
        (t.val=56 ∧ i.val≥5 ∧ i.val≠9) := by native_decide

#print axioms leastLayerWindow
#print axioms projectionBound
#print axioms equalityAt302
#print axioms noSwappedPeriod
#print axioms physical20
#print axioms survivingTranslations
end Dense64
