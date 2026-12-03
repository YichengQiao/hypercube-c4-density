import Sites75
namespace Deletion75
open Core75 Fold75 Degree75 Balance75 Bound75 Repair75 Sites75
set_option maxHeartbeats 3500000
set_option maxRecDepth 6000

theorem localBound (g r:Graph) (sq:free g) (k:Axis) (odd:oddShores r k)
    (x:Nat) (hx:x∈V) (a:Axis) (ak:a≠k) (yes:on g x a=true) (no:on r x a=false):
    atV (on r) x+atV (on r) (step x a) ≤ 7+2*delta g r+twin (shape (on r) k a x):=by
  let E:=on r
  let X:=on (extras g r)
  let y:=step x a
  let T:=twin (shape E k a x)
  have hy:y∈V:=small x a hx
  have xy:x≠y:=stepNe x a
  have nx:E x a=false:=no
  have ny:E y a=false:=(same _ _ _).trans no
  have z(j:Axis): (E x j).toNat+(E y j).toNat ≤
      (if j=a then 0 else 1)+(if j=a then 0 else dir X j)+
      (X (step x j) a).toNat+(if j=k then T else 0):=by
    by_cases e:j=a
    · subst j;simp [nx,ny]
    simp only [if_neg e]
    have c:=pair V List.nodup_range x y hx hy xy (fun i=>(X i j).toNat)
    change _+_≤dir X j at c
    have q:=sq x (List.mem_range.mp hx) a j (Ne.symm e)
    change ¬(_ ∧ _ ∧ on g y j=true ∧ _) at q
    cases u:E x j <;>cases v:E y j <;>try {simp <;>omega}
    cases w:E (step x j) a
    · by_cases jk:j=k
      · subst j
        have h:T=1:=by
          change (E x k && E y k && !E x a && !E (step x k) a).toNat=1
          simp [u,v,w,nx]
        simp [h];omega
      · have m:=odd x (List.mem_range.mp hx) a j (Ne.symm e) ak jk
        change even (E x a,E (step x j) a,E x j,E y j)=false at m
        simp [even,nx,u,v,w] at m
    · have t(b:Axis)(l:Nat)(present:E l b=true)(absent:on g l b=false):(X l b).toNat=1:=by
        change (E l b && !on g l b).toNat=1
        simp [present,absent]
      cases i:on g x j
      · have m:=t _ _ u i;simp;omega
      cases l:on g y j
      · have m:=t _ _ v l;simp;omega
      cases h:on g (step x j) a
      · have m:=t _ _ w h;simp;omega
      exact (q ⟨yes,i,l,h⟩).elim
  have u:=totalLe axes _ _ (fun j _=>z j)
  simp only [add,pick axes nodup k,if_pos (member k)] at u
  change atV E x+atV E y≤skip (fun _=>1) a+skip (dir X) a+
      total axes (fun j=>(X (step x j) a).toNat)+T at u
  have seven:=off (fun _=>1) a
  rw [const,axLen] at seven
  have t:=off (dir X) a
  change _+_=totD X at t
  have d:totD X=2*delta g r:=countG _
  have m:=gather (fun v=>(X v a).toNat) x hx
  change total axes (fun j=>(X (step x j) a).toNat)≤dir X a at m
  change atV E x+atV E y≤7+2*delta g r+T
  omega

theorem twoDeletions (g r:Graph) (sq:free g) (big:683≤edgeCount g)
    (k:Axis) (keep:agrees g r k) (odd:oddShores r k):2≤delta r g:=by
  have p:=sparseRepair g r sq big k keep odd
  obtain ⟨x,hx,a,ak,u,v⟩:=source g r k keep (by omega)
  have c:=cost g r sq k keep odd
  have d:=costTwin (on r) (same r) k a ak x hx
  have h:=localBound g r sq k odd x hx a ak u v
  have lower (i:Nat):5≤atV (on r) i+charge (atV (on r) i):=by
    have n:∀ v:Fin 5,5≤v.val+charge v.val:=by decide +kernel
    by_cases l:atV (on r) i<5
    · exact n ⟨_,l⟩
    · omega
  have f:=lower x
  have z:=lower (step x a)
  have w:=pair V List.nodup_range x (step x a) hx (small x a hx) (stepNe x a)
    (fun i=>charge (atV (on r) i))
  change _+_≤Q (on r) at w
  by_cases less:delta r g<2
  · omega
  · omega

def almost (g:Graph) (k:Axis):=∃r,agrees g r k ∧ oddShores r k ∧ delta r g≤1

theorem sharp (k:Axis) :
    (∀ g,free g → almost g k → edgeCount g≤682) ∧
     ∃ g,free g ∧ almost g k ∧ edgeCount g=682:=by
  constructor
  · rintro g sq ⟨r,keep,odd,few⟩
    by_cases h:683≤edgeCount g
    · have t:=twoDeletions g r sq h k keep odd
      omega
    · omega
  · obtain ⟨g,sq,⟨r,p,t,m⟩,e⟩:=(Repair75.sharp k).2
    exact ⟨g,sq,⟨r,p,t,by omega⟩,e⟩
#print axioms twoDeletions
#print axioms sharp
end Deletion75
