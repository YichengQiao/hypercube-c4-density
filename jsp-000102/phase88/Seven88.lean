import Five87
namespace Seven88
open Core75 Degree75 Fold75 Shared78 Project80 Columns79 Budget81 Defect80 Parity81 Threshold81
open Shore81
def low (g H:Graph)(i:Axis):=min (edits g H i true) (edits g H i false)
def flat (g H:Graph)(i:Axis)(n:Nat):=colCost g H i=0 ∧
  low g H i=n ∧ slots i (Anchor81.commonSlot g H i)=16
theorem cover (g H:Graph)(i:Axis)(c:Cases85.Case g H i 15 7):
  (0<colCost g H i ∧ colCost g H i≤5 ∧ 5≤low g H i) ∨
  flat g H i 4 ∨ flat g H i 5 ∨ flat g H i 6 ∨ flat g H i 7:=by
  have f(s:Bool):Copy81.fixed H i s:=fun x hx _ a b ne _ _=>c.near.1.1 x hx a b ne
  have e:=c.cost
  have a:=c.count
  have q:=Shore81.split g H i
  by_cases z:colCost g H i=0
  · have m:=c.flat z
    have r:=floor g H H i true c.near.1 (f true)
    have s:=floor g H H i false c.near.1 (f false)
    right
    unfold flat low
    omega
  have r:=strict g H H i true c.near (by omega) (f true)
  have s:=strict g H H i false c.near (by omega) (f false)
  left
  unfold low
  omega
def rejected (g:Graph)(n:Nat):=∀i H,Cases85.Case g H i 15 7→¬flat g H i n
structure Finite (g:Graph):Prop where
  arms:∀i H,Cases85.Case g H i 15 7→ 0<colCost g H i→colCost g H i≤5→5≤low g H i→False
  four:rejected g 4
  five:rejected g 4→rejected g 5
  six:rejected g 4→rejected g 5→rejected g 6
  seven:rejected g 4→rejected g 5→rejected g 6→rejected g 7
theorem excluded (g:Graph)(p:Finite g):Cases85.closed g 15 7:=by
  intro i H t
  have e:=p.four
  have l:=p.five e
  have m:=p.six e l
  rcases cover _ _ _ t with ⟨z,u,v⟩|x|x|x|x
  · exact p.arms _ _ t z u v
  · exact e _ _ t x
  · exact l _ _ t x
  · exact m _ _ t x
  · exact p.seven e l m _ _ t x
theorem nine (g:Graph)(ok:free g)(e:edgeCount g=683)(d:scaled g=456)
   (p:Depth86.Inputs g)(old:Five87.Finite g)(q:Finite g): (∀i,9≤value g i) ∧
   ∃i H,Cases85.Case g H i 15 (value g i) ∧ value g i≤13 ∧ colCost g H i≤4:=by
  obtain ⟨a,i,H,h,u,v⟩:=Five87.seven g ok e d p old
  refine ⟨?_,i,H,h,u,v⟩
  have k:value g i≠7:=by
    intro z
    rw [z]at h
    exact excluded _ q i H h
  obtain ⟨n,b,z,j,t⟩:=physical g
  have f:=t i
  have l:=a i
  intro x
  have m:=h.leastV x
  omega
#print axioms cover
#print axioms excluded
#print axioms nine
end Seven88
