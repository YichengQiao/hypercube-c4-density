import Cut

namespace Row353
set_option maxRecDepth 100000
set_option maxHeartbeats 5000000

def physicalEdges : List Nat := (List.range 8).flatMap fun i => (List.range 256).filterMap fun x =>
  if x.testBit i then none else some (8*x+i)
def edgeCount (g : Graph) := total physicalEdges g
def hasSyndrome (g : Graph) := ∀ f∈faces, (!(odd g f)) = odd switched f
def SquareFree (g : Graph) := ∀ f∈faces, full g f=false
def HitsEmpties (g : Graph) (edges : List Nat) :=
  ∀ f∈faces, empty g f=true → ∃ e∈edges, e∈sides f

private theorem distribute : ∀ a b c d i j k l : Bool,
    xor (xor (xor a i) (xor b j)) (xor (xor c k) (xor d l)) =
    xor (xor (xor a b) (xor c d)) (xor (xor i j) (xor k l)) := by decide +kernel

theorem source_odd_iff (g : Graph) :
    hasSyndrome g ↔ ∀ f∈faces, odd (source g) f=true := by
  have h (f : Face) : odd (source g) f=xor (odd g f) (odd switched f) := by
    exact distribute _ _ _ _ _ _ _ _
  constructor
  · intro hs f hf
    rw [h,←hs f hf]
    cases odd g f <;> rfl
  · intro hs f hf
    have a := hs f hf
    rw [h] at a
    cases hg : odd g f <;> cases ht : odd switched f <;> simp_all

private theorem count_join (g : Graph) (es : List Nat) :
    total es (unionGraph g) = total es g + ((es.filter switched).filter (fun e => !(g e))).length := by
  induction es with
  | nil => simp [total]
  | cons a t ih =>
    cases ha : g a <;> cases hs : switched a <;>
      simp only [total,List.map_cons,List.sum_cons,unionGraph,List.filter_cons,ha,hs,
        Bool.false_or,Bool.true_or,ite_true,ite_false,Bool.false_eq_true,Bool.not_true,
        Bool.not_false,List.length_cons,Bool.toNat_false,Bool.toNat_true] at * <;> omega

private theorem filterTotal (g : Graph) (es : List Nat) :
    (es.filter fun e => !(g e)).length = total es (fun e => !(g e)) := by
  induction es with
  | nil => simp [total]
  | cons a t ih => cases ha : g a <;> simp [List.filter,ha,total] at * <;> omega

private theorem switchedEdges : physicalEdges.filter switched =
  [521,586,650,515,523,516,524,589,653,6,14,38,543,591,655] := by decide +kernel

theorem union_count (g : Graph) : edgeCount (unionGraph g)=edgeCount g+(deaths g).length := by
  unfold edgeCount deaths
  rw [count_join,switchedEdges,filterTotal,filterTotal]
  simp only [support,total,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
  omega

theorem nonempty_union (g : Graph) (ho : ∀ f∈faces, odd (source g) f=true) :
    ∀ f∈faces, ∃e∈sides f,unionGraph g e=true := by
  intro f hf
  have h := ho f hf
  have ex : ∃e∈sides f,source g e=true := by
    cases a : source g f.1
    · cases b : source g f.2.1
      · cases c : source g f.2.2.1
        · cases d : source g f.2.2.2
          · simp [odd,a,b,c,d] at h
          · exact ⟨_,by simp [sides],d⟩
        · exact ⟨_,by simp [sides],c⟩
      · exact ⟨_,by simp [sides],b⟩
    · exact ⟨_,by simp [sides],a⟩
  obtain ⟨e,he,yes⟩ := ex
  exact ⟨e,he,by cases a : g e <;> cases b : switched e <;> simp_all [source,unionGraph]⟩

def pull (m : Nat → Nat) (g : Graph) (e : Nat) := g (m e)

structure PhysicalRelabel (m : Nat → Nat) : Prop where
  edgePerm : (physicalEdges.map m).Perm physicalEdges
  faceMap : ∀ f∈faces, ∃ q∈faces, ((sides f).map m).Perm (sides q)

private theorem permTotal {α : Type} (l r : List α) (p : α → Bool) (h : l.Perm r) :
    total l p=total r p := by
  induction h with
  | nil => rfl
  | cons a h ih => exact congrArg ((p a).toNat + ·) ih
  | swap a b l => change (p b).toNat+((p a).toNat+total l p)=(p a).toNat+((p b).toNat+total l p);omega
  | trans _ _ h1 h2 => exact h1.trans h2

theorem relabel_count (g : Graph) (m : Nat → Nat) (hm : PhysicalRelabel m) :
    edgeCount (pull m g)=edgeCount g := by
  have h := permTotal _ _ g hm.edgePerm
  simpa [edgeCount,total,pull,List.map_map,Function.comp_def] using h

theorem relabel_clean (g : Graph) (m : Nat → Nat) (hm : PhysicalRelabel m) (hc : SquareFree g) :
    SquareFree (pull m g) := by
  intro f hf
  obtain ⟨q,hq,perm⟩ := hm.faceMap f hf
  have miss : ∃e∈sides q, g e=false := by simpa [full] using hc q hq
  obtain ⟨e,he,hg⟩ := miss
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp (perm.mem_iff.mpr he)
  suffices ∃e∈sides f,pull m g e=false by simpa [full] using this
  exact ⟨x,hx,hg⟩

theorem identityRelabel : PhysicalRelabel id := by
  constructor
  · simp
  · intro f hf;exact ⟨f,hf,by simp⟩

#print axioms source_odd_iff
#print axioms union_count
#print axioms relabel_clean
end Row353

