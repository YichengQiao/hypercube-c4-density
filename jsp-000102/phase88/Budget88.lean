import Ring88
namespace Budget88
open Ring88 Core75
abbrev Board:=J→K→Option K
def mark (m:Board)(j:J)(t:K):=(m j t).isSome.toNat
def hit (m:Board)(e:Nat)(j:J)(t:K):Bool:=
    match m j t with | none=>false | some q=>co e (path j t q)
def price (m:Board)(e:Nat):=total rows fun j=>total ts fun t=>(hit m e j t).toNat
def bounded (m:Board)(b:Bool):=∀j,total ts (mark m j)≤stock b j
def eligible (m:Board)(b:Bool)(e:Nat):=e<2048 ∧ valid e=true ∧
   need b e≤(co e 0).toNat+price m e
theorem shotAny (e:Nat)(j:J)(t q:K)(h:co e (path j t q)=true):shot e j t=true:=by
  have qcases:∀v:K,v=0∨v=1∨v=2:=by decide +kernel
  rcases qcases q with z|z|z <;> subst q <;> simp [shot,h]
theorem reach (m:Board)(b:Bool)(e:Nat)(p:bounded m b)(h:eligible m b e):
   center e=true ∧ 2≤price m e:=by
  have u(j:J)(t:K):(hit m e j t).toNat≤mark m j t ∧
        (hit m e j t).toNat≤(shot e j t).toNat:=by
    unfold hit mark
    cases m j t with
    | none=>simp
    | some q=>
      cases v:co e (path j t q)
      · simp [v]
      · simp [v,shotAny _ _ _ _ v]
  have q:price m e≤total rows (fun j=>min (stock b j) (total ts (fun t=>(shot e j t).toNat))):=by
    apply totalLe
    intro j _
    have a:=totalLe ts _ _ (fun t _=>(u j t).1)
    have c:=totalLe ts _ _ (fun t _=>(u j t).2)
    have z:=p j
    omega
  have k:center e=true:=by
    cases z:center e
    · have w:=plan ⟨e,h.1⟩ h.2.1 z b
      change cap b e<need b e at w
      unfold cap at w
      have y:=h.2.2
      omega
    rfl
  obtain ⟨r,_,w⟩:=List.any_eq_true.mp k
  obtain ⟨s,_,l⟩:=List.any_eq_true.mp w
  have a:need b e=3:=by rw [←eq_of_beq l,exteriorNeed]
  have c:∀k:Bool,k.toNat≤1:=by decide
  have y:=c (co e 0)
  have t:=h.2.2
  exact ⟨k,by omega⟩

@[simp] theorem nullsum (l:List α):(l.map (fun _=>0:α→Nat)).sum=0:=by
  induction l with
  | nil=>rfl
  | cons a l ih=>simp [ih]
theorem exchange (u:List α)(v:List β)(f:α→β→Nat):
 total u (fun a=>total v (f a))=total v (fun b=>total u (fun a=>f a b)):=by
  induction u with
  | nil=>simp [total]
  | cons a u ih=>
    change total v (f a)+total u (fun a=>total v (f a))=
       total v (fun b=>f a b+total u (fun a=>f a b))
    rw [add,ih]
theorem unique (es:List Nat)(h:es.Nodup)(f:Nat→Bool)(v:Nat)
   (k:∀e∈es,f e=true→e=v):total es (fun e=>(f e).toNat)≤1:=by
  induction es with
  | nil=>simp [total]
  | cons a l ih=>
    obtain ⟨i,u⟩:=List.nodup_cons.mp h
    have p:=ih u (fun e he=>k e (by simp [he]))
    change (f a).toNat+total l (fun e=>(f e).toNat)≤1
    cases t:f a
    · simpa [t]using p
    have y:=k a (by simp) t
    have w:total l (fun e=>(f e).toNat)=total l (fun _=>0):=by
      apply totalCong
      intro e he
      cases q:f e
      · rfl
      have z:=k e (by simp [he]) q
      have eq:e=a:=z.trans y.symm
      exact False.elim (i (eq ▸ he))
    rw [w];simp [total]
theorem usage (m:Board)(b:Bool)(p:bounded m b)(es:List Nat)(h:es.Nodup)
   (k:∀e∈es,eligible m b e):total es (price m)≤6:=by
  have w(j:J)(t:K):total es (fun e=>(hit m e j t).toNat)≤mark m j t:=by
    cases u:m j t with
    | none=>simp [total,mark,hit,u]
    | some q=>
      have x:mark m j t=1:=by simp [mark,u]
      rw [x]
      apply unique es h (fun e=>hit m e j t) (exterior t q)
      intro e he yes
      obtain ⟨r,_,y⟩:=List.any_eq_true.mp (reach _ _ _ p (k e he)).1
      obtain ⟨s,_,z⟩:=List.any_eq_true.mp y
      have b0:=eq_of_beq z
      rw [←b0]at yes ⊢
      exact cells _ _ _ _ _ (by simpa [hit,u] using yes)
  have a(j:J):total es (fun e=>total ts (fun t=>(hit m e j t).toNat))≤stock b j:=by
    rw [exchange]
    exact Nat.le_trans (totalLe ts _ _ (fun t _=>w j t)) (p j)
  have z:=totalLe rows _ _ (fun j _=>a j)
  rw [stockSum,exchange]at z
  change total es (price m)≤6 at z
  exact z
theorem sufficient (m:Board)(b:Bool)(p:bounded m b)(es:List Nat)(h:es.Nodup)
   (k:∀e∈es,eligible m b e):es.length≤3:=by
  have lo:=totalLe es _ _ (fun e he=>(reach _ _ _ p (k e he)).2)
  have z:=usage m b p es h k
  have ar:∀us:List Nat,total us (fun _=>2)=2*us.length:=by
    intro us;induction us with
    | nil=>rfl
    | cons a u q=>simp only [total,List.map_cons,List.sum_cons,List.length_cons]at q ⊢;omega
  rw [ar]at lo
  omega
#print axioms reach
#print axioms sufficient
end Budget88
