import Arms83
namespace One84
open Core75 Arms83

theorem pack (es:List Nat)(a b r:Nat→Bool)
    (amount:size es a+size es b=14)(small:size es a≥4)(order:size es a≤size es b)
    (star:size es r=7)(budget:size es (within b r)≤2)
    (cross:size es (toggled a (toggled b r))=9):
    let n:=size es a
    let br:=size es (within b r)
    let k:=size es (elsewhere a (toggled b r))
    n≤7 ∧ k+6=n+br ∧ k≤3 ∧ (n=6 → br=0 → k=0):=by
  have u:=partition es a b r
  dsimp only
  omega
#print axioms pack
abbrev Face := Fin 5 × Fin 4
/-- Pairs are the numbers of prefix and still-to-be-placed edges in
    a physical horizontal square. At most three edges remain. -/
def gain (f:Face) := (f.1.val+f.2.val)/2-f.1.val/2
def old (f:Face) := if f.1.val%2=1 then f.2.val else 0
def loss (f:Face) := if (f.1.val+f.2.val)%2=0 then f.2.val else 0
def pairs (n:Nat):=n*(n-1)/2

theorem localBounds (f:Face):
    loss f ≤ 2*gain f ∧ gain f ≤ old f + pairs f.2.val := by
  have test:∀x:Fin 5,∀y:Fin 4,loss (x,y) ≤ 2*gain (x,y) ∧
     gain (x,y) ≤ old (x,y) + pairs y.val := by decide +kernel
  exact test f.1 f.2

/-- `start` lists the numbers of already odd horizontal squares at
each remaining edge. The three count hypotheses express positive
final loss, incidence with initially odd squares and the cube fact
that two distinct edges can share at most one square. -/
theorem someFirst (fs:List Face)(start:List Nat)
    (small:0<start.length ∧ start.length≤3)
    (positive:start.length≤total fs loss)
    (incidence:total fs old=start.sum)
    (simple:total fs (fun f=>pairs f.2.val)≤pairs start.length):
    start.length≤2*total fs gain ∧
    ∃h∈start,total fs gain≤start.length*h+pairs start.length:=by
  have low:=totalLe fs _ _ (fun f _=>(localBounds f).1)
  have high:=totalLe fs _ _ (fun f _=>(localBounds f).2)
  rw [scale] at low
  rw [add,incidence] at high
  refine ⟨by omega,?_⟩
  have bound:total fs gain≤start.sum+pairs start.length:=by omega
  have maxS (l:List Nat):l≠[]→∃h∈l,l.sum≤l.length*h:=by
    induction l with
    | nil=>simp
    | cons a t ih =>
      intro _
      by_cases e:t=[]
      · subst t; exact ⟨a,by simp,by simp⟩
      obtain ⟨h,mem,val⟩:=ih e
      by_cases le:a≤h
      · refine ⟨h,by simp [mem],?_⟩
        simp only [List.sum_cons,List.length_cons,Nat.succ_mul];omega
      · have g:=Nat.mul_le_mul_left t.length (show h≤a by omega)
        refine ⟨a,by simp,?_⟩
        simp only [List.sum_cons,List.length_cons,Nat.succ_mul];omega
  obtain ⟨h,hx,v⟩:=maxS start (by intro e; simp [e] at small)
  exact ⟨h,hx,by omega⟩
#print axioms someFirst
end One84
