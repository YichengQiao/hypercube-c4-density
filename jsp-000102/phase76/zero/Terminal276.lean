import Site76
namespace Terminal276
open Core75 Fold75 Degree75 Bound75 Sites75 Field76 Terminal176
set_option maxRecDepth 5500
set_option maxHeartbeats 800000

variable {E:Lab}{k i j m:Axis}{x:Nat}
def S (E:Lab)(k i j m:Axis)(x:Nat):=(R k i j m).filter (E x)
def high (E:Lab)(k i j m:Axis)(x:Nat):=total (S E k i j m x) (fun a=>degH E k (step x a))
def countBad (E:Lab)(k i j m:Axis)(x:Nat)(d:Axis):=total (S E k i j m x) (bad E x d)

theorem lenS (E:Lab)(k i j m:Axis)(x:Nat):(S E k i j m x).length=z (R k i j m) E x:=by
  have a:=const (S E k i j m x) 1
  rw [Nat.mul_one] at a
  rw [←a]
  unfold S z
  rw [filtered]
  apply totalCong
  intro b _
  cases E x b <;>rfl

theorem limit (ax:Ax k i j m)(od:Odd E k x):
    let n:=z (R k i j m) E x
    2*(countBad E k i j m x i+countBad E k i j m x m+high E k i j m x)+n*n≤15*n:=by
  have u:=clique E k x od i m ax.ik ax.mK ax.im (S E k i j m x)
    (List.filter_sublist.trans List.filter_sublist) (by
      intro a ha
      obtain ⟨l,v⟩:=List.mem_filter.mp ha
      have c:=other l
      exact ⟨c.2.1,c.2.2.2,v⟩)
  rw [lenS] at u
  exact u

theorem cost (ax:Ax k i j m)(st:steady E)(od:Odd E k x)
    (lo:∀b∈R k i j m,5≤atV E (step x b)) (mask:Axis→Nat)
    (bd:∀ b∈R k i j m,E x b=false → (E (step x b) k).toNat≤mask b):
    28+2*z (R k i j m) E x≤high E k i j m x+8+total (R k i j m) mask+
      value E k x i+value E k x j+value E k x m:=by
  have p(b:Axis)(hb:b∈R k i j m):value E k x b+2*(E x b).toNat≤
      (if E x b then degH E k (step x b) else 0)+2+mask b:=by
    unfold value
    cases v:E x b
    · have y:=lo b hb
      have w:=bd b hb v
      have t:=missing E k (step x b)
      have t' := HV E k (step x b)
      simp;omega
    · simp
  have q:=totalLe _ _ _ p
  simp only [add,scale,const,four ax,←filtered] at q
  change total (R k i j m) (value E k x)+2*z (R k i j m) E x≤
    high E k i j m x+8+total (R k i j m) mask at q
  have v:=sep ax (value E k x)
  rw [field E k x st od] at v
  omega

theorem price (E:Lab)(x:Nat)(k d:Axis):
    if E x d then value E k x d+(E (step x d) k).toNat=atV E (step x d)
    else value E k x d+atV E (step x d)=7+(E (step x d) k).toNat:=by
  have t:=missing E k (step x d)
  have l:=HV E k (step x d)
  cases h:E x d <;>simp [value,h] <;>omega

theorem clearBad (d:Axis)(zero:countBad E k i j m x d=0)
    (b:Axis)(hb:b∈R k i j m)(yes:E x b=true):E (step x b) d=true:=by
  have nb:b∈S E k i j m x:=List.mem_filter.mpr ⟨hb,yes⟩
  have l:=one (S E k i j m x) (List.filter_sublist.nodup (List.filter_sublist.nodup (HN k))) b nb (bad E x d)
  change _≤countBad E k i j m x d at l
  rw [zero] at l
  cases h:E (step x b) d <;>simp_all [bad]

theorem clearM (ax:Ax k i j m)(st:steady E)(h:Site E k i j m x)
    (g:Site E k j i m (step x m)) (od:Odd E k x)(ou:Odd E k (step x k))
    (q:Info E k i j m x):
    countBad E k i j m x m=0:=by
  have d:countBad E k i j m x i=2:=by
    have t(b:Axis)(hb:b∈S E k i j m x):bad E x i b=1:=by
      simp [bad,away ax h od b (List.mem_filter.mp hb).1]
    unfold countBad;rw [totalCong _ _ (fun _=>1) t,const,lenS,q.p]
  have w:=limit ax od
  dsimp only at w
  rw [q.p,d] at w
  have lower(b:Axis)(hb:b∈R k i j m):5≤atV E (step x b):=by
    obtain ⟨a,b₁,c,d⟩:=other hb
    exact (h.normals b a b₁ c d).1
  have z:=cost ax st od lower (fun b=>(E (step x b) k).toNat) (fun _ _ _=>Nat.le_refl _)
  have n:= (singleton ax st h q od ou).1
  unfold u at n
  rw [q.p,n] at z
  have a:=price E x k i
  have b:=price E x k j
  have c:=price E x k m
  obtain ⟨t,l,_⟩:=fullBits h
  simp only [h.no,h.ui,h.dy,t,l,h.dj,h.bridge,g.dx,g.ti,
    Bool.false_eq_true,↓reduceIte,Bool.toNat_false,Bool.toNat_true] at a b c
  omega

theorem exchange (k i j m:Axis):R k j i m=R k i j m:=by
  unfold R
  simp only [and_left_comm]

theorem badM (ax:Ax k i j m)(st:steady E)(h:Site E k i j m x)
    (g:Site E k j i m (step x m)) (od:Odd E k x)(ou:Odd E k (step x k))
    (q:Info E k i j m x)(n:u (R k j i m) E k (step x m)=1):
    1≤countBad (fold E k) k i j m x m:=by
  have z:=clearM ax st h g od ou q
  have clean:∀ b∈R k i j m,E x b=true → E (step x b) k=false:=(singleton ax st h q od ou).2
  by_cases zero:countBad (fold E k) k i j m x m=0
  · have row(b:Axis)(hb:b∈R k i j m):(E x b).toNat≤(E (step (step x m) b) k).toNat:=by
      cases v:E x b
      · simp
      have t:=clearBad m z b hb v
      have c:=clean b hb v
      have d:fold E k x b=true:=by simp [fold,(other hb).1,h.ti,c,v]
      have w:=clearBad m zero b hb d
      simp only [fold,if_neg ax.mK,c,commute x b m,t] at w
      cases e:E (step (step x m) b) k <;>simp_all
    have y:=totalLe _ _ _ row
    rw [exchange k i j m] at n
    change Terminal276.z (R k i j m) E x ≤ u (R k i j m) E k (step x m) at y
    rw [q.p,n] at y
    omega
  · omega

theorem clearI (ax:Ax k i j m)(st:steady E)(h:Site E k i j m x)
    (g:Site E k j i m (step x m)) (od:Odd E k x)(ou:Odd E k (step x k))
    (q:Info E k i j m x)(q':Info E k j i m (step x m))
    (n:u (R k j i m) E k (step x m)=1):
    countBad (fold E k) k i j m x i=0 ∧ atV (fold E k) (step x i)=5:=by
  let F:=fold E k
  have fo:Odd F k x:=by
    intro a ha b hb ne
    exact (parity E k a b (HM.mp ha) (HM.mp hb) x).trans (od a ha b hb ne)
  have w:=limit ax fo
  have count:z (R k i j m) F x=3:=q.f
  dsimp only at w;rw [count] at w
  have lower(b:Axis)(hb:b∈R k i j m):5≤atV F (step x b):=by
    obtain ⟨a,b₁,c,d⟩:=other hb
    exact (h.normals b a b₁ c d).2.1
  have ft(t:Nat):F t k=E t k:=by simp [F,fold]
  have clean:= (singleton ax st h q od ou).2
  have upper(b:Axis)(hb:b∈R k i j m)(no:F x b=false):(F (step x b) k).toNat≤0:=by
    by_cases v:E x b=true
    · simp [ft,clean b hb v]
    · have l:E x b=false:=Bool.eq_false_iff.mpr v
      simp [F,foldArm E k b x (other hb).1,h.ti,l] at no
      simp [ft,no]
  have l:=cost ax (stay E st k) fo lower (fun _=>0) upper
  change 28+2*z (R k i j m) F x≤high F k i j m x+8+total (R k i j m) (fun _=>0)+
      value F k x i+value F k x j+value F k x m at l
  rw [count,const,Nat.mul_zero] at l
  have a:=price F x k i
  have b:=price F x k j
  have c:=price F x k m
  obtain ⟨t,y,_⟩:=fullBits h
  have fi:F x i=false:=by simp [F,fold,ax.ik,h.ti,h.ui,h.no]
  have fj:F x j=false:=by simp [F,fold,ax.jk,h.ti,t,y]
  have fm:F x m=false:=by simp [F,fold,ax.mK,h.ti,g.ti,h.bridge]
  have hi:5≤atV F (step x i):=h.fy
  have hj:atV F (step x j)=5:=h.fj
  have hm:atV F (step x m)=4:=q'.dx
  simp only [fi,fj,fm,ft,h.ui,t,g.ti,Bool.false_eq_true,↓reduceIte,
    Bool.toNat_false,Bool.toNat_true] at a b c
  have pay:1≤countBad F k i j m x m:=badM ax st h g od ou q n
  change countBad F k i j m x i=0 ∧ atV F (step x i)=5
  omega

theorem finish (ax:Ax k i j m)(st:steady E)(h:Site E k i j m x)
    (g:Site E k j i m (step x m)) (od:Odd E k x)(ou:Odd E k (step x k))
    (q:Info E k i j m x)(q':Info E k j i m (step x m))
    (n:u (R k j i m) E k (step x m)=1):False:=by
  obtain ⟨count,dy⟩:=clearI ax st h g od ou q q' n
  obtain ⟨one,clean⟩:=singleton ax st h q od ou
  let y:=step x i
  let Y:=step y k
  let F:=fold E k
  have row(b:Axis)(hb:b∈R k i j m):(E Y b).toNat+(F Y b).toNat+
      (E x b).toNat+2*(E (step x b) k).toNat≤1+(F y b).toNat:=by
    have eq:F x b=true → E (step x b) k=E (step y b) k:=by
      intro v
      have a:=clearBad i count b hb v
      have t:=away ax h od b hb
      simp [fold,ax.ik,t,commute x b i] at a
      exact a
    have a:=allow ax h od ou b hb
    rw [q.bit] at a
    have c:=rule st h b hb
    have test:∀ X B C u v:Bool,Arm75.allowed true ⟨X,B,C,u,v⟩ →
       (X=true → u=false) → (xor X u=true → u=v) →
       C.toNat+(xor C (!v)).toNat+X.toNat+2*u.toNat≤1+(xor (!X) (!v)).toNat:=by
      unfold Arm75.allowed;decide +kernel
    unfold F Y y
    rw [c.2.2.2.2,c.2.2.1]
    unfold F y at eq
    rw [c.2.1] at eq
    exact test _ _ _ _ _ a (clean b hb) eq
  have z₁:=totalLe _ _ _ row
  simp only [add,scale,const,four ax] at z₁
  change z (R k i j m) E Y+z (R k i j m) F Y+z (R k i j m) E x+
     2*u (R k i j m) E k x≤4+z (R k i j m) F y at z₁
  have z₂:4≤z (R k i j m) E Y+z (R k i j m) F Y:=q.hi
  have z₃:z (R k i j m) F y+2=5:=q.g.trans dy
  rw [one,q.p] at z₁
  omega

theorem impossible (r:Graph)(k i j m:Axis)(x:Nat)(hx:x∈V)(ik:i≠k)(jk:j≠k)(mk:m≠k)
    (ij:i≠j)(im:i≠m)(jm:j≠m)(odd:oddShores r k)
    (h:Site (on r) k i j m x)(h':Site (on r) k j i m (step x m)):False:=by
  have ax:Ax k i j m:=⟨ik,jk,mk,ij,im,jm⟩
  have bx:Ax k j i m:=⟨jk,ik,mk,Ne.symm ij,jm,im⟩
  have o(t:Nat)(ht:t∈V):Odd (on r) k t:=by
    intro a ha b hb ne;exact odd t (List.mem_range.mp ht) a b ne (HM.mp ha) (HM.mp hb)
  have a:=o x hx
  have b:=o _ (small x k hx)
  have c:=o _ (small x m hx)
  have d:=o _ (small _ k (small x m hx))
  have q:=info ax (same r) h h' a b
  have u:=info bx (same r) h' (by rw [twice];exact h) c d
  exact finish ax (same r) h h' a b q u (singleton bx (same r) h' u c d).1
#print axioms impossible
end Terminal276

