import Parity81
namespace Type83
open Core75 Fold75 Degree75 Shared78 Project80 PairBase78 Budget81 Defect80 Columns79 Parity81
set_option maxHeartbeats 1200000
set_option maxRecDepth 5800
def oddAt (g H:Graph)(a:Axis):=colCost g H a%2
def oneEven (g:Graph)(h:Axis):=∀a:Axis,col g a%2=if a=h then 0 else 1

theorem multigraph (g:Graph)(i j:Axis)(ne:i≠j):
    ∃w:Nat,total V (defect g i j)=4*((col g i + col g j)%2+2*w):=by
  have p:=Parity81.pair g i j ne
  exact ⟨total V (defect g i j)/8,by omega⟩

theorem distinguished (g:Graph)(h:Axis)(a:oneEven g h):7≤value g h:=by
  have x:=a h
  simp only [↓reduceIte]at x
  have j(k:Axis)(mem:k∈plane h):4≤total V (defect g h k):=by
    have ne:=((memCommon h h k).mp mem).1
    have t:=a k
    rw [if_neg ne]at t
    obtain ⟨w,u⟩:=multigraph g h k (Ne.symm ne)
    omega
  have t:=totalLe (plane h) _ _ j
  rw [const,seven]at t
  change 7*4≤crossing g h at t
  have c:crossing g h=4*value g h:=(column g h).1
  omega

theorem signs (g H:Graph)(h:Axis)(a:oneEven g h)(o:allOdd H):
    (∀i:Axis,oddAt g H i=if i=h then 1 else 0) ∨
    (∀i:Axis,oddAt g H i=if i=h then 0 else 1):=by
  have p(i:Axis):oddAt g H i=if i=h then col H h%2 else 1-col H h%2:=by
    have q:=Columns79.parity g H i
    have u:=allParity H o i h
    have e:=a i
    unfold oddAt
    by_cases t:i=h
    · rw [if_pos t] at e ⊢;omega
    rw [if_neg t]at e ⊢;omega
  by_cases t:col H h%2=1
  · left;intro i;rw [p i,t]
  have e:col H h%2=0:=by omega
  right;intro i;rw [p i,e]

theorem smallFlat (g H:Graph)(h i:Axis)(a:oneEven g h)(o:allOdd H)
    (small:value g i<7)(flat:colCost g H i=0):
    i≠h ∧ ∀j:Axis,oddAt g H j=if j=h then 1 else 0:=by
  have ne:i≠h:=by
    intro eq;subst i
    have t:=distinguished g h a
    omega
  refine ⟨ne,?_⟩
  rcases signs g H h a o with x|x
  · exact x
  have q:=x i
  rw [if_neg ne,oddAt,flat]at q
  omega
theorem profileA (g:Graph)(h:Axis)(a:isA g h):oneEven g h:=by
  intro i
  by_cases t:i=h
  · subst i;simp [a.1]
  simp [t,a.2 i t]
theorem profileB (g:Graph)(h k:Axis)(evenCol:col g h=86)
    (high:col g k=87)(other:∀i,i≠h→i≠k→col g i=85):oneEven g h:=by
  intro i
  by_cases t:i=h
  · subst i;simp [evenCol]
  by_cases u:i=k
  · subst i;simp [t,high]
  simp [t,other i t u]
theorem rigid (f:Axis→Nat)(l:List Axis)(a:∀i∈l,4≤f i)
    (b:total l f=total l (fun _=>4)):∀i∈l,f i=4:=by
  induction l with
  | nil=>simp
  | cons k l ih=>
    have w:=a k (by simp)
    have j(i:Axis)(u:i∈l):4≤f i:=a i (by simp [u])
    have x:=totalLe l _ _ j
    change f k+total l f=4+total l (fun _=>4)at b
    change total l (fun _=>4)≤total l f at x
    intro i mem
    rcases List.mem_cons.mp mem with e|e
    · subst i;omega
    exact ih j (by omega) i e
theorem uniquePair (g:Graph)(h:Axis)(a:oneEven g h)(attained:value g h=7)
    (k:Axis)(kh:k≠h):total V (defect g h k)=4:=by
  have x:=a h
  simp only [↓reduceIte]at x
  let f:=fun i=>total V (defect g h i)
  have j(u:Axis)(mem:u∈plane h):4≤f u:=by
    have ne:=((memCommon h h u).mp mem).1
    have t:=a u
    rw [if_neg ne]at t
    obtain ⟨w,r⟩:=multigraph g h u (Ne.symm ne)
    unfold f;omega
  have c:crossing g h=4*value g h:=(column g h).1
  change total (plane h) f=4*value g h at c
  have b:total (plane h) f=total (plane h) (fun _=>4):=by rw [const,seven];omega
  exact rigid f (plane h) j b k ((memCommon h h k).mpr ⟨kh,kh⟩)
#print axioms uniquePair
#print axioms distinguished
#print axioms signs
#print axioms smallFlat
end Type83
