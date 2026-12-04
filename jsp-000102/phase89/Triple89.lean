import Nine89
namespace Triple89
open Core75 Fold75 Degree75 Shared78 Project80 PairBase78 Budget81 Defect80 Parity81
set_option maxRecDepth 5400
set_option maxHeartbeats 2000000
theorem pairCap (W:Graph)(i j:Axis):2*cost W i j≤col W i+col W j:=by
  by_cases h:i=j
  · simp [Parity81.cost,h]
  have cap:total V (defect W i j)≤256:=by
    have t:=totalLe V (defect W i j) (fun _=>1) (by
      intro x _;unfold defect;rw [if_neg h];cases even (shape (on W) i j x)<;>simp)
    rw [const] at t
    exact t
  have b:=pair W i j h
  omega
theorem account (g W:Graph)(h:Ledger80.represents g W)(i:Axis):
    value g i+2*total axes (cost W i)=edgeCount W+6*col W i:=by
  have q:crossing g i+crossing W i=7*256:=by
    unfold crossing slots
    rw [←add]
    have t(j:Axis)(hj:j∈plane i):total V (defect g i j)+total V (defect W i j)=256:=by
      have ne:=Ne.symm ((memCommon i i j).mp hj).1
      rw [←add]
      have e(x:Nat)(hx:x∈V):defect g i j x+defect W i j x=1:=by
        unfold defect;rw [if_neg ne, if_neg ne,h x hx i j ne];cases even (shape (on W) i j x)<;>rfl
      rw [totalCong _ _ _ e,const];rfl
    rw [totalCong _ _ _ t,const,seven]
  have a:=(column g i).1
  obtain ⟨b,c⟩:=column W i
  omega

abbrev Row:=Axis→Nat
abbrev Table:=Axis→Row
def grid (T:Table):=total axes fun i=>total axes (T i)
theorem gridAdd (P Q:Table):grid (fun i j=>P i j+Q i j)=grid P+grid Q:=by simp only [grid,add]
theorem gridScale (P:Table):grid (fun i j=>2*P i j)=2*grid P:=by simp only [grid,scale]
theorem gridLe (P Q:Table)(h:∀i j,P i j≤Q i j):grid P≤grid Q:=
  totalLe _ _ _ (fun i _=>totalLe _ _ _ (fun j _=>h i j))
theorem mirror (P:Table):grid (fun i j=>P j i)=grid P:=(swapTotals axes axes P).symm
theorem totalCost (g W:Graph)(h:Ledger80.represents g W)(d:scaled g=456)(sz:edgeCount W=15):
    grid (cost W)=48:=by
  have a:=Parity81.mass g
  have t:=totalCong axes _ _ (fun i _=>account g W h i)
  simp only [add,scale,const]at t
  change total axes (value g)+2*grid (cost W)=8*edgeCount W+6*edgeCount W at t
  omega
def low (g:Graph)(i:Axis):=value g i==13
def pick (g:Graph)(q:Row)(i:Axis):=if low g i then q i else 0
def hit (g:Graph):=pick g (fun _=>1)
theorem three (g W:Graph)(gg:edgeCount g=683)(d:scaled g=456)(sz:edgeCount W=15)
    (all:∀i,13≤value g i)(bad:∀i,value g i=13→4≤col W i):
    total axes (hit g)=3 ∧ 12≤total axes (pick g (col W)):=by
  obtain ⟨n,a,_,e,p⟩:=physical g
  have b:=totalLe axes (fun _=>15) (fun i=>value g i+2*hit g i) (by
    intro i _;have w:=p i;have m:=all i
    unfold hit pick low
    by_cases c:value g i=13 <;> simp [c] <;>omega)
  have c:=totalLe axes (fun i=>4*hit g i) (pick g (col W)) (by
    intro i _;unfold hit pick low
    by_cases b:value g i=13
    · simpa [b] using bad i b
    simp [b])
  have r:=totalLe axes (pick g (col W)) (col W) (by intro i _; unfold pick;split <;> omega)
  change _≤edgeCount W at r
  rw [const,add,scale]at b
  change 8*15≤_ at b
  rw [scale]at c
  omega
theorem dependency (g W:Graph)(d:scaled g=456)(sz:edgeCount W=15)
    (h:Ledger80.represents g W)(m:Nat)(u:total axes (hit g)=m+1):
    2*(m+1)+6*total axes (pick g (col W))≤48+m*total axes (pick g (col W)):=by
  let K:=pick g (col W)
  let X:Table:=fun i j=>if low g i then cost W i j else 0
  let Y:Table:=fun i j=>if low g i && low g j then cost W i j else 0
  let Z:Table:=fun i j=>if i=j then 0 else K i * hit g j
  have sy(i j:Axis):cost W i j=cost W j i:=by
    unfold Parity81.cost;rw [exchange W i j];by_cases a:i=j <;>simp [a,eq_comm]
  have a:=gridLe (fun i j=>X i j+X j i) (fun i j=>cost W i j+Y i j) (by
    intro i j;unfold X Y;dsimp only;rw [sy j i]
    cases low g i <;>cases low g j<;>simp)
  rw [gridAdd,gridAdd,mirror X,totalCost _ _ h d sz]at a
  have b:=gridLe (fun i j=>2*Y i j) (fun i j=>Z i j+Z j i) (by
    intro i j;unfold Y Z K hit pick;dsimp only
    by_cases k:i=j
    · simp [k,Parity81.cost]
    have l:=pairCap W i j
    cases low g i<;>cases low g j<;>simp [k,Ne.symm k,l])
  rw [gridScale,gridAdd,mirror Z]at b
  have z(i:Axis):total axes (Z i)=m*K i:=by
    have s:=Core75.pick axes Sites75.nodup i (fun _=>K i)
    rw [if_pos (Sites75.member i)]at s
    have w(j:Axis):Z i j+(if j=i then K i else 0)=K i*hit g j:=by
      unfold Z
      by_cases e:j=i
      · subst j;unfold K hit pick;cases low g i <;>simp
      simp [e,Ne.symm e]
    have p:=totalCong axes _ _ (fun j _=>w j)
    rw [add,s,scale,u,Nat.mul_add,Nat.mul_one,Nat.mul_comm (K i) m]at p
    omega
  have f(i:Axis):total axes (X i)=hit g i+3*K i:=by
    have t:=account g W h i
    unfold X hit K pick low
    by_cases p:value g i=13
    · simp [p]; change total axes (Parity81.cost W i)=1+3*col W i;omega
    simp [p,const]
  unfold grid at a b
  simp only [z,f,add,scale]at a b
  change 2*(m+1)+6*total axes K≤48+m*total axes K
  omega
theorem pivot (g W:Graph)(gg:edgeCount g=683)(d:scaled g=456)(sz:edgeCount W=15)
    (h:Ledger80.represents g W)(all:∀i,13≤value g i):
    ∃i,value g i=13 ∧ col W i≤3:=by
  apply Classical.byContradiction
  intro no
  obtain ⟨u,v⟩:=three g W gg d sz all (by
    intro i p;by_cases a:col W i≤3
    · exact False.elim (no ⟨i,p,a⟩)
    omega)
  have q:=dependency g W d sz h 2 u
  omega
theorem narrow (g W:Graph)(gg:edgeCount g=683)(d:scaled g=456)(sz:edgeCount W=15)
    (h:Ledger80.represents g W)(all:∀i,13≤value g i)
    (j:Axis)(evenCols:∀i,i≠j→col W i%2=0):
    ∃i,value g i=13 ∧ col W i≤2:=by
  apply Classical.byContradiction
  intro no
  have bad(i:Axis)(p:value g i=13):3≤col W i:=by
    by_cases a:col W i≤2
    · exact False.elim (no ⟨i,p,a⟩)
    omega
  obtain ⟨n,a,_,e,p⟩:=physical g
  have b:=totalLe axes (fun _=>15) (fun i=>value g i+2*hit g i) (by
    intro i _;have w:=p i;have m:=all i
    unfold hit pick low
    by_cases c:value g i=13 <;> simp [c] <;>omega)
  have c:=totalLe axes (fun i=>4*hit g i) (fun i=>pick g (col W) i+(if i=j then 1 else 0)) (by
    intro i _;unfold hit pick low;dsimp only
    by_cases b:value g i=13
    · have e:=bad i b
      by_cases ne:i=j
      · rw [if_pos ne];simp [b];omega
      have l:=evenCols i ne
      simp [b,ne];omega
    simp [b])
  have r:=totalLe axes (pick g (col W)) (col W) (by intro i _; unfold pick;split <;> omega)
  change _≤edgeCount W at r
  rw [const,add,scale]at b
  change 8*15≤_ at b
  rw [scale,add,Core75.pick axes Sites75.nodup j (fun _=>1),if_pos (Sites75.member j)]at c
  have options:total axes (hit g)=3∨total axes (hit g)=4:=by omega
  rcases options with x|x
  · have q:=dependency g W d sz h 2 x
    omega
  have q:=dependency g W d sz h 3 x
  omega
#print axioms dependency
#print axioms pivot
#print axioms narrow
end Triple89
