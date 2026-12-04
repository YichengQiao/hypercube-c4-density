import Sparse91
namespace Words91
open Core75 Fold75 Edge76 Rows91 Ledger80
set_option maxHeartbeats 1200000
set_option maxRecDepth 4000
def decodeKey (n:Nat):Key:=slot (n/8) ⟨n%8,by omega⟩
theorem decode_addr (x:Nat)(i:Axis):decodeKey (addr x i)=slot x i:=by
  have h:(addr x i)/8=min x (step x i):=by unfold addr;have:=i.isLt;omega
  have q:(addr x i)%8=i.val:=by unfold addr;have:=i.isLt;omega
  have u:(⟨addr x i%8,by omega⟩:Axis)=i:=Fin.ext q
  unfold decodeKey;rw [u,h]
  by_cases b:x≤step x i
  · rw [Nat.min_eq_left b]
  · rw [Nat.min_eq_right (by omega),ends]

private theorem singleUpper (n:Nat):sum (single (decodeKey n) 1)≤1:=by
  by_cases v:valid (decodeKey n)
  · rw [singles _ v];exact Nat.le_refl _
  have h:=Edge76.eq (single (decodeKey n) 1) (fun _=>0) (by
    intro t a
    have ne:t≠decodeKey n:=fun eq=>v (eq ▸ a)
    simp [single,ne])
  rw [h];simp [sum,const]
def unitCost (l:List Nat) (e:Key):=total l (fun n=>single (decodeKey n) 1 e)
private theorem fullCost (l:List Nat):sum (unitCost l)≤l.length:=by
  induction l with
  | nil=>change sum (fun _=>0)≤0;simp[sum,const]
  | cons n xs ih=>
    change sum (fun e=>single (decodeKey n) 1 e+unitCost xs e)≤xs.length+1
    rw [Edge76.plus];have:=singleUpper n;omega
private theorem counted (l:List Nat) (n:Nat) (nmem:n∈l):1≤unitCost l (decodeKey n):=by
  induction l with
  | nil=>simp at nmem
  | cons m xs ih=>
    change 1≤single (decodeKey m) 1 (decodeKey n)+unitCost xs (decodeKey n)
    rcases List.mem_cons.mp nmem with h|h
    · subst m;simp[single]
    · have:=ih h;omega

def edits (l:List Nat):Graph:=fun e=>l.contains e
def outside (l:List Nat)(k:Axis):=l.filter (fun e=>e%8!=k.val)
theorem bound (g:Graph)(l:List Nat)(k:Axis)(f:free g)(p:represents g (edits l))
    (b:(outside l k).length≤3):edgeCount g≤682:=by
  apply Sparse91.pattern g (edits l) k f p
  let U:=residue (edits l) k
  have q:=Edge76.le (w U) (unitCost (outside l k)) (by
    intro e v
    cases h:value U e
    · simp [w,h]
    have m:addr e.2 e.1∈outside l k:=by
      simpa [U,value,residue,edits,on,outside]using h
    have z:=counted _ _ m
    rw [decode_addr,home _ v]at z
    simpa [w,h]using z)
  rw [mass]at q
  exact Nat.le_trans q (Nat.le_trans (fullCost _) b)
#print axioms bound
end Words91
