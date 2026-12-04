import Seven88
import Nine84
namespace Nine89
open Core75 Degree75 Fold75 Shared78 Project80 Columns79 Budget81 Defect80 Parity81 Threshold81
open Shore81 Seven88

theorem square (u v f g c:Nat)(hu:u≥9)(hv:v≥9)
    (iu:u+2*f=11)(iv:v+2*g=11)(roots:2*c≤11)
    (all:48+2*(c+f+g)=6*11):False:=by omega

def chart (g H:Graph)(i:Axis)(n:Nat):Prop:=colCost g H i=0 ∧
  low g H i=n ∧ slots i (Anchor81.commonSlot g H i)=12
def rises (g H:Graph)(i:Axis):=0<colCost g H i ∧ colCost g H i≤7 ∧ 4≤low g H i
theorem cover (g H:Graph)(i:Axis)(c:Cases85.Case g H i 15 9):
  rises g H i ∨ ∃n,3≤n ∧ n≤7 ∧ chart g H i n:=by
  have f(s:Bool):Copy81.fixed H i s:=fun x hx _ a b ne _ _=>c.near.1.1 x hx a b ne
  have e:=c.cost
  have a:=c.count
  have q:=Shore81.split g H i
  by_cases z:colCost g H i=0
  · have m:=c.flat z
    have r:=floor g H H i true c.near.1 (f true)
    have s:=floor g H H i false c.near.1 (f false)
    right
    refine ⟨low g H i,?_,?_,z,rfl,by omega⟩ <;> unfold low <;> omega
  have r:=strict g H H i true c.near (by omega) (f true)
  have s:=strict g H H i false c.near (by omega) (f false)
  left
  unfold rises low
  omega
def rejected (g:Graph)(n:Nat):=∀i H,Cases85.Case g H i 15 9→¬chart g H i n
def noRises (g:Graph):=∀i H,Cases85.Case g H i 15 9→¬rises g H i
theorem shorter (g H:Graph)(i:Axis)(c:Cases85.Case g H i 15 9)
   (a:noRises g)(b:rejected g 3):∃n,4≤n ∧ n≤7 ∧ chart g H i n:=by
  rcases cover _ _ _ c with e|⟨n,r,t,v⟩
  · exact False.elim (a i H c e)
  have p:n≠3:=fun h=>b i H c (h ▸ v)
  exact ⟨n,by omega,t,v⟩
structure Finite (g:Graph):Prop where
  vertical:noRises g
  nested:rejected g 3
  next:∀n,4≤n→n≤7→(∀k,3≤k→k<n→rejected g k)→rejected g n
theorem excluded (g:Graph)(a:Finite g):Cases85.closed g 15 9:=by
  have e:∀n,3≤n→n≤7→rejected g n:=by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih=>
      intro lo hi
      by_cases p:n=3
      · subst n;exact a.nested
      exact a.next n (by omega) hi (fun k d s=>ih k s d (by omega))
  intro i H c
  obtain ⟨n,u,v,w⟩:=shorter g H i c a.vertical a.nested
  exact e n (by omega) v i H c w
theorem eleven (g:Graph)(ok:free g)(e:edgeCount g=683)(d:scaled g=456)
   (p:Depth86.Inputs g)(old:Five87.Finite g)(q:Seven88.Finite g)(s:Finite g):
   (∀i,11≤value g i) ∧ ∃i H,Cases85.Case g H i 15 (value g i) ∧
      (value g i=11 ∨ value g i=13) ∧ colCost g H i≤4:=by
  obtain ⟨a,i,H,h,u,v⟩:=Seven88.nine g ok e d p old q
  have k:value g i≠9:=by
    intro z
    rw [z]at h
    exact excluded _ s i H h
  obtain ⟨n,b,z,j,t⟩:=physical g
  have f:=t i
  have l:=a i
  exact ⟨fun x=>Nat.le_trans (by omega) (h.leastV x),i,H,h,by omega,v⟩
#print axioms excluded
#print axioms eleven
#print axioms square
#print axioms cover
#print axioms shorter
end Nine89
