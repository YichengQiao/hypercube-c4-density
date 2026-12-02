import Orbit63

namespace OrbitSize63
open LocalCaps63 Orbit63
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

@[irreducible] private def tbl : Array (Array Nat) :=
  (((include_str "orbit960.txt").trim.splitOn "\n").map
    (fun ln=>((ln.splitOn " ").map String.toNat!).toArray)).toArray
@[irreducible] private def field (i c : Nat) := (tbl[i]?.getD #[])[c]?.getD 0
@[irreducible] private def word (i : Nat) := field i 0
private def parent (i : Fin 960) : Fin 960 := ⟨field i.val 1 % 960,Nat.mod_lt _ (by decide)⟩
private def generator (i : Fin 960) : Fin 5 := ⟨field i.val 2 % 5,Nat.mod_lt _ (by decide)⟩
private def neighbor (i : Fin 960) (k : Fin 5) : Fin 960 :=
  ⟨field i.val (3+k.val) % 960,Nat.mod_lt _ (by decide)⟩

private theorem vertexRange (k : Fin 5) (x : Fin 32) : moveVertex k x.val < 32 := by
  decide +revert +kernel
private theorem root : word 0=18575904 := by native_decide
private theorem adj : ∀(i : Fin 960) (k : Fin 5) (x : Fin 32),
    (word (neighbor i k).val).testBit x.val=(word i.val).testBit (moveVertex k x.val) := by
  native_decide
private theorem earlier : ∀i : Fin 960,i.val≠0 →
    (parent i).val<i.val ∧ neighbor (parent i) (generator i)=i := by
  native_decide

def bits (h : Mask) := (List.range 32).map h
private def represents (h : Mask) (i : Fin 960) : Prop :=
  ∀ x : Fin 32, h x.val=(word i.val).testBit x.val
private theorem rootMatch : represents MaskBridge63.hole 0 := by
  intro x;change (18575904:Nat).testBit x.val=(word 0).testBit x.val;rw [root]
private theorem nextMatch {h : Mask} {i : Fin 960} (m : represents h i) (k : Fin 5) :
    represents (h ∘ moveVertex k) (neighbor i k) := by
  intro x
  exact (m ⟨_,vertexRange k x⟩).trans (adj i k x).symm

private theorem complete {h : Mask} (orb : InOrbit h) : ∃i,represents h i := by
  induction orb with
  | initial=>exact ⟨0,rootMatch⟩
  | step _ k ih=>obtain ⟨i,hi⟩:=ih; exact ⟨neighbor i k,nextMatch hi k⟩

private theorem reachable (n : Nat) : ∀ hn:n<960, ∃h,InOrbit h ∧ represents h ⟨n,hn⟩ := by
  induction n using Nat.strongRecOn with
  | ind n ih=>
    intro hn
    by_cases zero:n=0
    · subst n; exact ⟨_,.initial,rootMatch⟩
    let i : Fin 960:=⟨n,hn⟩
    have z:=earlier i zero
    obtain ⟨h,member,m⟩:=ih (parent i).val z.1 (parent i).isLt
    have mm:=nextMatch m (generator i)
    rw [z.2] at mm
    exact ⟨_,.step member (generator i),mm⟩

private def key (i : Nat) := bits (fun x=>(word i).testBit x)
def codes := (List.range 960).map key

private theorem bits_eq {h : Mask} {i : Fin 960} (m : represents h i) : bits h=key i.val := by
  apply List.map_congr_left
  intro x hx
  exact m ⟨x,List.mem_range.mp hx⟩

theorem exact (bs : List Bool) : (∃h,InOrbit h ∧ bits h=bs) ↔ bs∈codes := by
  constructor
  · rintro ⟨h,hmem,rfl⟩
    obtain ⟨i,m⟩:=complete hmem
    exact List.mem_map.mpr ⟨_,List.mem_range.mpr i.isLt,(bits_eq m).symm⟩
  · intro hit
    obtain ⟨n,hn,rfl⟩:=List.mem_map.mp hit
    obtain ⟨h,mem,m⟩:=reachable n (List.mem_range.mp hn)
    exact ⟨h,mem,bits_eq m⟩

theorem exactly960 : codes.length=960 ∧ codes.Nodup := by native_decide
theorem tenHoles (bs : List Bool) (present : bs∈codes) : bs.count true=10 := by
  have all : codes.all (fun s=>decide (s.count true=10))=true := by native_decide
  exact of_decide_eq_true (List.all_eq_true.mp all bs present)

def cellOf (y : Nat) : Fin 4 := ⟨y/32%4,Nat.mod_lt _ (by decide)⟩
def addressOf (y : Nat) := ((List.range 32).find? (fun x=>Exceptional63.vertex (cellOf y) x==y)).getD 32
private theorem addressInverse (r : Fin 4) (x : Fin 32) :
    cellOf (Exceptional63.vertex r x.val)=r ∧ addressOf (Exceptional63.vertex r x.val)=x.val ∧
      Exceptional63.vertex r x.val<128 := by decide +revert +kernel
def packed (h : Fin 4→Mask) : Mask := fun y=>h (cellOf y) (addressOf y)
theorem separates (h h' : Fin 4→Mask) (r : Fin 4) (x : Fin 32) (different : h r x.val≠h' r x.val) :
    ∃y<128, packed h y≠packed h' y := by
  have z:=addressInverse r x
  refine ⟨_,z.2.2,?_⟩
  simpa only [packed,z.1,z.2.1] using different
theorem independentPlacements : codes.length^4=849346560000 := by
  rw [exactly960.1]
#print axioms exact
#print axioms exactly960
#print axioms tenHoles
#print axioms separates
#print axioms independentPlacements
end OrbitSize63
