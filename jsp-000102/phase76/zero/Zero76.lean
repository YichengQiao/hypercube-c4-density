import Deletion75
namespace Zero76
open Core75 Fold75 Degree75 Balance75 Bound75 Repair75 Sites75
set_option maxHeartbeats 1500000
set_option maxRecDepth 6000

def pane (k a b:Axis) := a≠k ∧ b≠k ∧ a≠b
instance (k a b:Axis) : Decidable (pane k a b) := inferInstanceAs (Decidable (_≠_ ∧ _≠_ ∧ _≠_))
theorem six : ∀ k a:Axis, total axes (fun b=>if pane k a b then 1 else 0) ≤ 6:=by decide +kernel

def good (F:Lab) (k a b:Axis) (x:Nat) := if pane k a b then up (shape F a b x) else 0
def s (F:Lab) (k a:Axis) (x:Nat) := total axes (fun b=>good F k a b x)
def sumS (D F:Lab) (k:Axis) := total V fun x=>total axes fun a=>(D x a).toNat*s F k a x

theorem mirror (F:Lab) (k a b:Axis) (x:Nat):good F k b a x=good F k a b x:=by
  have u:∀ p q r t:Bool,up (r,t,p,q)=up (p,q,r,t):=by decide +kernel
  have m:pane k b a=pane k a b:=by simp only [pane,ne_eq,eq_comm (a:=b) (b:=a),and_left_comm]
  simp only [good,m];split <;>try rfl
  exact u _ _ _ _
theorem across (F:Lab) (st:steady F) (k a b:Axis) (x:Nat):
    good F k a b (step x b)=good F k a b x:=by
  have z:F (step (step x b) a) b=F (step x a) b:=by rw [commute,st]
  have u:∀ p q r t:Bool,up (q,p,r,t)=up (p,q,r,t):=by decide +kernel
  unfold good;split <;>try rfl
  simp only [shape,twice,z,st x b]
  exact u _ _ _ _

theorem cover (D F:Lab) (st:steady F) (k:Axis)
    (hit:∀ a b x,x∈V → good F k a b x≠0 →
      D x a=true ∨ D (step x b) a=true ∨ D x b=true ∨ D (step x a) b=true):
    horFaces F k up ≤ 4*sumS D F k :=by
  let L:=fun a b x=>(D x a).toNat*good F k a b x
  let B:=fun a b=>total V (L a b)
  have e(a b:Axis):hf F k up a b=total V (good F k a b):=by
    by_cases m:pane k a b
    · have n:¬(a=k∨b=k∨a=b):=by simp only [pane,ne_eq,←not_or] at m; simp_all
      simp only [hf,hor,if_neg n,census]
      apply totalCong;intro x _;simp [good,m]
    · have n:a=k∨b=k∨a=b:=by apply Classical.byContradiction;intro w;apply m;simpa [pane] using w
      simp only [hf,hor,if_pos n]
      rw [show good F k a b=(fun _=>0) from funext fun x=>by simp [good,m],const];simp
  have le(a b:Axis):hf F k up a b≤2*B a b+2*B b a:=by
    have p(x:Nat)(hx:x∈V):good F k a b x≤
        L a b x+L a b (step x b)+L b a x+L b a (step x a):=by
      by_cases zero:good F k a b x=0
      · omega
      rcases hit a b x hx zero with d|d|d|d <;>
        simp only [L,across F st, mirror F k a b,d,Bool.toNat_true,Nat.one_mul] <;>omega
    have t:=totalLe V _ _ p
    simp only [add,repeatSum] at t
    unfold B;rw [e];omega
  have u:=monoBox _ _ le
  simp only [plus,times] at u
  have v:box (fun a b=>B b a)=box B:=swapTotals axes axes _
  rw [v] at u
  have t:box B=sumS D F k:=by
    unfold B;rw [swapBox (fun x a b=>L a b x)]
    unfold box L sumS s;simp only [scale]
  change horFaces F k up ≤ 2*box B+2*box B at u
  omega

theorem crude (F:Lab) (k a:Axis) (x:Nat):s F k a x≤6:=by
  apply Nat.le_trans _ (six k a)
  apply totalLe;intro b _
  unfold good;split <;>try omega
  exact Bool.toNat_le _

theorem axisSize (D:Lab) (st:steady D) (x:Nat) (hx:x∈V) (a:Axis):
    2*(D x a).toNat≤dir D a:=by
  have h:=pair V List.nodup_range x (step x a) hx (small x a hx) (stepNe x a)
    (fun y=>(D y a).toNat)
  rw [st] at h
  change _≤dir D a at h
  omega

theorem degreeSize (D:Lab) (st:steady D) (x:Nat) (hx:x∈V):
    2*atV D x≤totD D:=by
  have h:=totalLe axes _ _ (fun a _=>axisSize D st x hx a)
  rw [scale] at h
  exact h

def flipped (D F:Lab):Lab:=fun x a=>D x a && !F x a
theorem flippedSteady (D F:Lab)(u:steady D)(v:steady F):steady (flipped D F):=by
  intro x a;unfold flipped;rw [u,v]

theorem smallScore (F:Lab) (k a:Axis) (x:Nat) (no:F x a=false):
    s F k a x ≤ 2+charge (atV F x):=by
  have bd:∀ b:Axis,good F k a b x+(F x b).toNat+(if b=a then 1 else 0)≤1:=by
    intro b;by_cases ab:b=a
    · subst b;simp [good,pane,no]
    simp only [if_neg ab,Nat.add_zero]
    by_cases p:pane k a b
    · have v:∀ u v w:Bool,up (false,u,v,w)+v.toNat≤1:=by decide +kernel
      simp only [good,if_pos p,shape,no]; exact v _ _ _
    · simp only [good,if_neg p,Nat.zero_add];exact Bool.toNat_le _
  have h:=totalLe axes _ _ (fun b _=>bd b)
  rw [add,add,const,axLen,pick axes nodup,if_pos (member a)] at h
  change s F k a x+atV F x+1≤8*1 at h
  have z:∀ i:Fin 8, 5≤i.val+charge i.val:=by decide +kernel
  have t:5≤atV F x+charge (atV F x):=z ⟨atV F x,by omega⟩
  omega

theorem overlap (E:Lab)(k a:Axis)(x:Nat)
    (ne:a≠k) (lo:10≤atV E x+atV E (step x a))
    (nf:fold E k x a=true)(yes:E x a=true):
    ∃ b,pane k a b ∧ E x b=true ∧ E (step x a) b=true:=by
  have cross:E x k≠E (step x a) k:=by
    intro e;simp [fold,ne,e,yes] at nf
  apply Classical.byContradiction;intro no
  have z(b:Axis):(E x b).toNat+(E (step x a) b).toNat≤1+(if b=a then 1 else 0):=by
    cases s:E x b <;>cases t:E (step x a) b <;>try {simp}
    by_cases m:b=a
    · simp [m]
    have bk:b≠k:=by intro p;subst b;exact cross (s.trans t.symm)
    exact (no ⟨b,⟨ne,bk,Ne.symm m⟩,s,t⟩).elim
  have m:=totalLe axes _ _ (fun b _=>z b)
  rw [add,add,const,axLen,pick axes nodup,if_pos (member a)] at m
  change atV E x+atV E (step x a)≤8*1+1 at m
  omega

theorem missing (F:Lab)(k a b:Axis)(x:Nat)(p:pane k a b)
    (bad:up (shape F a b x)=0):s F k a x≤5:=by
  have t(i:Axis):good F k a i x+(if i=b then 1 else 0)≤if pane k a i then 1 else 0:=by
    by_cases h:i=b
    · subst i;simp [good,p,bad]
    simp only [if_neg h,good,Nat.add_zero]
    split <;>try omega
    exact Bool.toNat_le _
  have t:=totalLe axes _ _ (fun i _=>t i)
  rw [add,pick axes nodup,if_pos (member b)] at t
  have v:=six k a
  unfold s
  omega

structure Pure (g r:Graph) (k:Axis):Prop where
  keep:agrees g r k
  odd:oddShores r k
  free:free g
  size:totD (on (extras r g))=4
  sub:∀ x∈V,∀ a,on g x a=false → on r x a=false

variable {g r:Graph} {k:Axis}

theorem present (p:Pure g r k)(x:Nat)(hx:x∈V)(a:Axis)
    (del:on (extras r g) x a=true): on g x a=true ∧ on r x a=false ∧ a≠k:=by
  change (on g x a && !on r x a)=true at del
  simp only [Bool.and_eq_true,Bool.not_eq_true'] at del
  refine ⟨del.1,del.2,?_⟩
  intro e;subst a;have h:=p.keep x hx;simp_all

theorem intact (p:Pure g r k)(x:Nat)(hx:x∈V)(a:Axis)
    (same:on (extras r g) x a≠true):on g x a=on r x a:=by
  change (on g x a && !on r x a)≠true at same
  have h:=p.sub x hx a
  cases x₁:on g x a <;>cases x₂:on r x a <;> simp_all

theorem noUp (p:Pure g r k):horFaces (on g) k up=0:=by
  have val(a b:Axis):hf (on g) k up a b=0:=by
    by_cases no:a=k∨b=k∨a=b
    · simp [hf,hor,no]
    have m:pane k a b:=by simpa [pane] using no
    simp only [hf,hor,if_neg no,census]
    have z(x:Nat)(hx:x∈V):up (shape (on g) a b x)=0:=by
      have w:=noSolid g p.free a b m.2.2 x hx
      have y:=p.odd x (List.mem_range.mp hx) a b m.2.2 m.1 m.2.1
      have l:∀ i j u v:Bool,solid (i,j,u,v)=0 → up (i,j,u,v)≠0 →
          i=false ∧ j=false ∧ u=false ∧ v=false:=by decide +kernel
      by_cases ok:up (shape (on g) a b x)=0
      · exact ok
      obtain ⟨i,j,u,v⟩:=l _ _ _ _ w ok
      simp only [shape,p.sub x hx a i,p.sub _ (small x b hx) a j,
         p.sub x hx b u,p.sub _ (small x a hx) b v] at y
      contradiction
    rw [totalCong _ _ (fun _=>0) z,const];simp
  change box (hf (on g) k up)=0
  rw [show hf (on g) k up=(fun _ _=>0) from funext fun a=>funext (val a)]
  simp [box,const]

theorem weighted (p:Pure g r k):horFaces (fold (on g) k) k up≤
    4*sumS (on (extras r g)) (fold (on g) k) k:=by
  apply cover _ _ (stay _ (same g) k)
  intro a b x hx h
  by_cases m:pane k a b
  · simp only [good,if_pos m] at h
    apply Classical.byContradiction;intro no
    simp only [not_or] at no
    have y:=p.odd x (List.mem_range.mp hx) a b m.2.2 m.1 m.2.1
    have z:=parity (on g) k a b m.1 m.2.1 x
    have u:shape (on g) a b x=shape (on r) a b x:=by
      simp only [shape,intact p _ hx _ no.1,intact p _ (small x b hx) _ no.2.1,
         intact p _ hx _ no.2.2.1,intact p _ (small x a hx) _ no.2.2.2]
    rw [u,y] at z
    have v:∀ i j u v:Bool,even (i,j,u,v)=false → up (i,j,u,v)=0:=by decide +kernel
    exact h (v _ _ _ _ z)
  · simp [good,m] at h

theorem witness (p:Pure g r k)(lo:∀ x∈V,5≤atV (on g) x)
    (x:Nat)(hx:x∈V)(a:Axis)(del:on (extras r g) x a=true)(nf:fold (on g) k x a=true):
    ∃ b,pane k a b ∧ on g x b=true ∧ on g (step x a) b=true ∧
      on g (step x b) a=false ∧ (on (extras r g) x b=true ∨ on (extras r g) (step x a) b=true) ∧
      s (fold (on g) k) k a x≤5:=by
  obtain ⟨yes,no,ne⟩:=present p x hx a del
  have high:10≤atV (on g) x+atV (on g) (step x a):=Nat.add_le_add (lo x hx) (lo _ (small x a hx))
  obtain ⟨b,m,u,v⟩:=overlap (on g) k a x ne high nf yes
  have absent:on g (step x b) a=false:=by
    cases e:on g (step x b) a
    · rfl
    · exact (p.free x (List.mem_range.mp hx) a b m.2.2 ⟨yes,u,v,e⟩).elim
  refine ⟨b,m,u,v,absent,?_,?_⟩
  · apply Classical.byContradiction;intro n
    simp only [not_or] at n
    have z:=p.odd x (List.mem_range.mp hx) a b m.2.2 m.1 m.2.1
    simp only [shape,no,p.sub _ (small x b hx) _ absent,←intact p _ hx _ n.1,
      ←intact p _ (small x a hx) _ n.2,u,v] at z
    contradiction
  · apply missing _ _ _ _ _ m
    have l:∀ i j u v:Bool,even (i,j,u,v)=false → up (i,j,u,v)=0:=by decide +kernel
    have z:=parity (on g) k a b m.1 m.2.1 x
    have t:even (shape (on g) a b x)=false:=by simp [shape,yes,u,v,absent,even]
    exact l _ _ _ _ (z.trans t)

theorem three (D:Lab)(a b c:Axis)(ab:a≠b)(ac:a≠c)(bc:b≠c):
    dir D a+dir D b+dir D c≤totD D:=by
  have p:=totalLe axes (fun x=>(if x=a then dir D x else 0)+
    (if x=b then dir D x else 0)+(if x=c then dir D x else 0)) (dir D)
    (by intro x _;by_cases e:x=a <;>by_cases f:x=b <;>by_cases g:x=c <;>simp_all)
  simpa only [add,pick axes nodup,if_pos (member a),if_pos (member b),if_pos (member c),totD] using p

theorem someFlip (p:Pure g r k)(lo:∀ x∈V,5≤atV (on g) x)
    (x:Nat)(hx:x∈V)(a:Axis)(del:on (extras r g) x a=true):
    2≤totD (flipped (on (extras r g)) (fold (on g) k)):=by
  let D:=on (extras r g)
  let F:=fold (on g) k
  let J:=flipped D F
  have steadyJ:steady J:=flippedSteady D F (same _) (stay _ (same g) k)
  have pos (w:Nat)(hw:w∈V)(b:Axis)(u:D w b=true)(v:F w b=false):2≤totD J:=by
    have t:=axisSize J steadyJ w hw b
    have z:J w b=true:=by simp [J,flipped,u,v]
    have m:=one axes nodup b (member b) (dir J)
    change _≤totD J at m
    rw [z,Bool.toNat_true] at t
    omega
  cases i:F x a
  · exact pos x hx a del i
  obtain ⟨b,m,_,_,h,both,_⟩:=witness p lo x hx a del i
  have size (w:Nat)(hw:w∈V)(a:Axis)(u:D w a=true):2≤dir D a:=by
    have t:=axisSize D (same _) w hw a
    rw [u,Bool.toNat_true] at t
    omega
  have stepB (w:Nat)(hw:w∈V)(v:D w b=true)(no:on g (step w b) a=false):2≤totD J:=by
    cases j:F w b
    · exact pos w hw b v j
    obtain ⟨c,n,_,yes,_,e,_⟩:=witness p lo w hw b v j
    have ac:a≠c:=by intro u;subst c;rw [no] at yes;contradiction
    have z:=three D a b c m.2.2 ac n.2.2
    have l:=size x hx a del
    have t:=size w hw b v
    have u:2≤dir D c:=by
      rcases e with f|f
      · exact size w hw c f
      · exact size _ (small w b hw) c f
    have y:totD D=4:=p.size
    omega
  rcases both with u|u
  · exact stepB x hx u h
  · apply stepB _ (small x a hx) u
    rw [commute,same,h]

theorem weakS (D F:Lab) (k:Axis):sumS D F k≤6*totD D:=by
  have le(x:Nat)(a:Axis):(D x a).toNat*s F k a x≤6*(D x a).toNat:=by
    have h:=crude F k a x
    cases D x a <;>simp_all
  have h:=totalLe V _ _ (fun x _=>totalLe axes _ _ (fun a _=>le x a))
  simp only [scale] at h
  rw [countV]
  exact h

theorem strongS (p:Pure g r k)(lo:∀ x∈V,5≤atV (on g) x):
    let D:=on (extras r g)
    let F:=fold (on g) k
    sumS D F k+3*totD (flipped D F)≤20+2*Q F:=by
  let D:=on (extras r g)
  let F:=fold (on g) k
  let J:=flipped D F
  have u:totD D=4:=p.size
  have le(x:Nat)(hx:x∈V)(a:Axis):(D x a).toNat*s F k a x+3*(J x a).toNat ≤
      5*(D x a).toNat+charge (atV F x)*(D x a).toNat:=by
    cases d:D x a
    · simp [J,flipped,d]
    cases f:F x a
    · have z:=smallScore F k a x f
      simp [J,flipped,d,f];omega
    · obtain ⟨_,_,_,_,_,_,v⟩:=witness p lo x hx a d f
      change s F k a x≤5 at v
      simp [J,flipped,d,f];omega
  have row(x:Nat)(hx:x∈V):total axes (fun a=>(D x a).toNat*s F k a x)+3*atV J x ≤
      5*atV D x+2*charge (atV F x):=by
    have h:=totalLe axes _ _ (fun a _=>le x hx a)
    simp only [add,scale] at h
    change _+3*atV J x≤5*atV D x+charge (atV F x)*atV D x at h
    have y:=degreeSize D (same _) x hx
    have z:=Nat.mul_le_mul_left (charge (atV F x)) (show atV D x≤2 by omega)
    omega
  have h:=totalLe V _ _ row
  simp only [add,scale,←countV,u] at h
  exact h

theorem noPure (g r:Graph) (sq:free g) (big:683≤edgeCount g)
    (k:Axis) (keep:agrees g r k) (odd:oddShores r k)
    (two:delta r g=2) (zero:delta g r=0):False:=by
  let D:=on (extras r g)
  let F:=fold (on g) k
  have u:totD D=4:=by
    have v:totD D=2*delta r g:=countG _
    omega
  have p:Pure g r k:=by
    refine ⟨keep,odd,sq,u,?_⟩
    intro x hx a no
    cases e:on r x a
    · rfl
    let M:=on (extras g r)
    have h:M x a=true:=by change (on r x a && !on g x a)=true;simp [no,e]
    have t:=axisSize M (same _) x hx a
    rw [h,Bool.toNat_true] at t
    have l:=one axes nodup a (member a) (dir M)
    have c:totD M=2*delta g r:=countG _
    change _≤totD M at l
    omega
  have z:=identity g k
  dsimp only at z
  rw [noUp p,noVer g sq k] at z
  have w:=weighted p
  have h:64+56*Q (on g)+8*Q F≤4*sumS D F k:=by
    unfold F D
    omega
  have w:=weakS D F k
  have low:∀ x∈V,5≤atV (on g) x:=by
    intro x hx
    have a:=one V List.nodup_range x hx (fun t=>charge (atV (on g) t))
    change _≤Q (on g) at a
    have c:∀ i:Fin 5,0<charge i.val:=by decide +kernel
    by_cases v:atV (on g) x<5
    · have l:0<charge (atV (on g) x):=c ⟨_,v⟩
      omega
    · omega
  obtain ⟨x,hx,a,_,y,n⟩:=source g r k keep (by omega)
  have hit:D x a=true:=by change (on g x a && !on r x a)=true;simp [y,n]
  have b:2≤totD (flipped D F):=someFlip p low x hx a hit
  have t:sumS D F k+3*totD (flipped D F)≤20+2*Q F:=strongS p low
  omega
#print axioms noPure
end Zero76

