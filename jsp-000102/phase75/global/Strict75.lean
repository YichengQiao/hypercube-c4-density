import LeanParity74

namespace Strict75
open QuarterCuts69 Full62 Physical66 Move74 Shift74 LeanParity74
open Transfer63 (tot)
set_option maxHeartbeats 1600000

/-- Mark sites of one parity and one original occupancy in a specified column. -/
def marks (g u : Graph) (d : Axis) (s b : Bool) : Prop :=
  ∀ k, u k=true → k%8=d.val ∧ parity (k/8)=s ∧ g k=b

/-- A selected edge parallel to one in U in a square with both transverse edges. -/
def blocker (g u : Graph) (d : Axis) (k : Nat) : Prop :=
  g k=true ∧ ∃ z<256, ∃ j : Axis, d≠j ∧ on g z j=true ∧ on g (step z d) j=true ∧
    ((on u z d=true ∧ k=addr (step z j) d) ∨ (on u (step z j) d=true ∧ k=addr z d))

noncomputable def neighbors (g u : Graph) (d : Axis) : Graph := by
  classical exact fun k=>decide (blocker g u d k)

def strict (g : Graph) (p : Axis→Bool) : Prop :=
  ∀ d, 64≤direction g d → ∀ u, marks g u d (p d) false →
  0 < direction u d → direction u d < direction (neighbors g u d) d

private theorem axisCode (x : Nat) (d : Axis) : addr x d % 8 = d.val := by
  unfold addr
  have:=d.isLt
  omega
private theorem across (x : Fin 256) (d j : Axis) (ne : d≠j) :
    parity (addr (step x.val j) d/8) = !(parity (addr x.val d/8)) := by native_decide +revert
private theorem memN (g u : Graph) (d : Axis) (k : Nat) :
    neighbors g u d k=true ↔ blocker g u d k := by
  classical simp [neighbors]
theorem opposite {g u : Graph} {d : Axis} {s : Bool}
    (hu : marks g u d s false) : marks g (neighbors g u d) d (!s) true := by
  intro k hk
  obtain ⟨v,z,hz,j,ne,_,_,hit⟩:=(memN ..).mp hk
  have q:=across ⟨z,hz⟩ d j ne
  rcases hit with ⟨pick,rfl⟩ | ⟨pick,rfl⟩
  · exact ⟨axisCode ..,q.trans (congrArg Bool.not (hu _ pick).2.1),v⟩
  · have t:=(hu _ pick).2.1
    have eq : (!parity (addr z d/8))=s:=q.symm.trans t
    exact ⟨axisCode ..,by simpa using congrArg Bool.not eq,v⟩

private def flip (g u w : Graph) : Graph := fun k=> u k || (g k && !w k)
private theorem elsewhere {g u : Graph} {d a : Axis} {s b : Bool}
    (h : marks g u d s b) (ne : a≠d) (x : Nat) : on u x a=false := by
  cases e:on u x a
  · rfl
  · exact (ne (Fin.ext ((axisCode x a).symm.trans (h _ e).1))).elim
private theorem other {g u w : Graph} {d a : Axis} {s : Bool}
    (hu : marks g u d s false) (hw : marks g w d (!s) true) (ne : a≠d) (x : Nat) :
    on (flip g u w) x a=on g x a := by
  change (on u x a || on g x a && !on w x a)=_
  simp [elsewhere hu ne x,elsewhere hw ne x]
private theorem picked {g u w : Graph} {k : Nat} (p : flip g u w k=true) :
    u k=true ∨ (g k=true ∧ w k=false) := by
  simpa [flip] using p

theorem safe {g u w : Graph} {d : Axis} {s : Bool} (sq : free g)
    (hu : marks g u d s false) (hw : marks g w d (!s) true)
    (covers : ∀ k, blocker g u d k → w k=true) : free (flip g u w) := by
  intro z hz a b ab hit
  let f:=flip g u w
  have here (j : Axis) (ne : d≠j) (e : on f z d=true)
      (m : on f z j=true) (n : on f (step z d) j=true) (r : on f (step z j) d=true) : False :=by
    have m':=(other hu hw (Ne.symm ne) z).symm.trans m
    have n':=(other hu hw (Ne.symm ne) (step z d)).symm.trans n
    rcases picked e with a | ⟨a,e0⟩ <;> rcases picked r with b | ⟨b,r0⟩
    · have q:=across ⟨z,hz⟩ d j ne
      have q' : s= !s := ((hu _ b).2.1.symm.trans q).trans (congrArg Bool.not (hu _ a).2.1)
      cases s <;> contradiction
    · have v:=covers _ ⟨b,z,hz,j,ne,m',n',Or.inl ⟨a,rfl⟩⟩
      exact Bool.noConfusion (v.symm.trans r0)
    · have v:=covers _ ⟨a,z,hz,j,ne,m',n',Or.inr ⟨b,rfl⟩⟩
      exact Bool.noConfusion (v.symm.trans e0)
    · exact sq z hz d j ne ⟨a,m',n',b⟩
  by_cases e:a=d
  · subst a;exact here b ab hit.1 hit.2.1 hit.2.2.1 hit.2.2.2
  by_cases t:b=d
  · subst b;exact here a (Ne.symm ab) hit.2.1 hit.1 hit.2.2.2 hit.2.2.1
  simp only [other hu hw e, other hu hw t] at hit
  exact sq z hz a b ab hit

private theorem split (g : Graph) (d : Axis) (s : Bool) :
    size g d s+size g d (!s)=direction g d := by
  have part (v : List Nat) (f : Nat→Nat) :
      tot (v.filter (fun u=>parity u==s)) f +
      tot (v.filter (fun u=>parity u== !s)) f=tot v f :=by
    induction v with
    | nil=> rfl
    | cons a l ih=>
      cases s <;> cases z:parity a <;> simp [tot,List.filter_cons,z] at * <;> omega
  exact part (lows d) _
private theorem bound (g : Graph) (d : Axis) (s : Bool) : size g d s ≤ 64 := by
  have card : (group d s).length=64 := by native_decide +revert
  have v:=(present g d (group d s)).1
  rw [card] at v
  exact v
private theorem label (x : Nat) (d : Axis) (s : Bool) (mem : x∈group d s) :
    parity (addr x d/8)=s:=by
  obtain ⟨hx,hp⟩:=List.mem_filter.mp mem
  have e:=front x d hx
  have t:=d.isLt
  have a: addr x d / 8=x:=by omega
  rw [a];exact of_decide_eq_true hp

private theorem tally (v : List α) (a b c : α→Nat)
    (eq : ∀ x∈v, a x+b x=c x) : tot v a+tot v b=tot v c:=by
  induction v with
  | nil=>rfl
  | cons x l ih=>
    have h:=eq x (.head _)
    have t:=ih (fun z hz=>eq z (.tail _ hz))
    change a x+tot l a+(b x+tot l b)=c x+tot l c
    omega
private theorem absent {g u : Graph} {d : Axis} {s b : Bool}
    (hu : marks g u d s b) (x : Nat) (q : parity (addr x d/8)= !s) :
    on u x d=false:=by
  cases h:on u x d
  · rfl
  · have eq:(!s)=s:=q.symm.trans (hu _ h).2.1
    cases s <;> contradiction
private theorem pure {g u : Graph} {d : Axis} {s b : Bool}
    (hu : marks g u d s b) : direction u d=size u d s:=by
  have h:=split u d s
  have zero : size u d (!s)=0 := by
    have go (v : List Nat) (off : ∀ x∈v, on u x d=false) :
        tot v (fun x=>(on u x d).toNat)=0:=by
      induction v with
      | nil=>rfl
      | cons x l ih=>
        change (on u x d).toNat+tot l (fun x=>(on u x d).toNat)=0
        rw [off x (.head _),ih (fun y hy=>off y (.tail _ hy))]
        rfl
    exact go _ (fun x hx=>absent hu x (label x d (!s) hx))
  omega
private theorem balance {g u w : Graph} {d : Axis} {s : Bool}
    (hu : marks g u d s false) (hw : marks g w d (!s) true) :
    size g d s+direction u d=size (flip g u w) d s ∧
    size (flip g u w) d (!s)+direction w d=size g d (!s):=by
  rw [pure hu,pure hw]
  constructor
  · apply tally
    intro x hx
    have no:=absent hw x (by simpa using label x d s hx)
    change (on g x d).toNat+(on u x d).toNat=(on u x d || on g x d && !on w x d).toNat
    cases h:on u x d
    · simp [no]
    · have t:on g x d=false:=(hu _ h).2.2
      simp [t]
  · apply tally
    intro x hx
    have no:=absent hu x (label x d (!s) hx)
    change (on u x d || on g x d && !on w x d).toNat+(on w x d).toNat=(on g x d).toNat
    cases h:on w x d
    · simp [no]
    · have t:on g x d=true:=(hw _ h).2.2
      simp [no,t]
private theorem pad {g u : Graph} {d : Axis} {s : Bool}
    (hu : marks g u d s false) (large : 64≤direction g d) (n : Nat) :
    ∀ w, marks g w d (!s) true → direction w d+n=direction u d →
    ∃ t, marks g t d (!s) true ∧ direction t d=direction u d ∧
      (∀ k, w k=true → t k=true) :=by
  induction n with
  | zero=>intro w hw eq;exact ⟨w,hw,eq,fun _ h=>h⟩
  | succ n ih=>
    intro w hw eq
    have a:=balance hu hw
    have c:=bound (flip g u w) d s
    have r:=split g d s
    have pos:0<size (flip g u w) d (!s):=by omega
    obtain ⟨x,hx,v⟩:=(present _ d _).2 pos
    have lab:=label x d (!s) hx
    have no:=absent hu x lab
    obtain ⟨old,unmarked⟩:g (addr x d)=true ∧ w (addr x d)=false:=by
      rcases picked v with y | h
      · exact Bool.noConfusion (y.symm.trans no)
      · exact h
    let b:=write w d x true
    have hb:marks g b d (!s) true:=by
      intro k p
      by_cases hit:k=addr x d
      · subst k; exact ⟨axisCode ..,lab,old⟩
      · exact hw k (by simpa [b,write,hit] using p)
    have more:direction b d=direction w d+1:=by
      rw [pure hb,pure hw]
      have nd:(group d (!s)).Nodup:=(List.nodup_range.filter _).filter _
      apply increment (group d (!s)) nd x hx
      · simp [b,write,on,unmarked]
      · intro y hy ne
        have g1:=front x d (List.mem_filter.mp hx).1
        have g2:=front y d (List.mem_filter.mp hy).1
        have t:addr y d≠addr x d:=by omega
        simp [on,b,write,t]
    obtain ⟨t,ht,et,inc⟩:=ih b hb (by omega)
    exact ⟨t,ht,et,fun k hk=>inc k (by simp [b,write,hk])⟩

private theorem scoreDrop (d : Axis) (v : List Axis) (f h : Axis→Nat)
    (hit : d∈v) (nd : v.Nodup) (dec : f d < h d) (off : ∀ a, a≠d → f a=h a) :
    tot v f<tot v h:=by
  induction v with
  | nil=>simp at hit
  | cons a l ih=>
    change f a+tot l f < h a+tot l h
    have t:=List.nodup_cons.mp nd
    by_cases eq:a=d
    · subst a
      have same:tot l f=tot l h:=by
        apply congrArg List.sum
        apply List.map_congr_left
        intro z hz; exact off z (fun e=>t.1 (e ▸ hz))
      omega
    · have h1:=off a eq
      have h2:=ih ((List.mem_cons.mp hit).resolve_left (Ne.symm eq)) t.2
      omega

theorem improve (g : Graph) (h : free g) (p : Axis→Bool) (d : Axis)
    (large : 64≤direction g d) (u : Graph) (hu : marks g u d (p d) false)
    (pos : 0<direction u d) (bad : direction (neighbors g u d) d≤direction u d) :
    ∃ b, free b ∧ (∀ a,direction b a=direction g a) ∧ score b p < score g p :=by
  obtain ⟨w,hw,m,cover⟩:=pad hu large (direction u d-direction (neighbors g u d) d)
     (neighbors g u d) (opposite hu) (by omega)
  let b:=flip g u w
  have safeB:free b:=safe h hu hw (fun k hit=>cover k ((memN ..).mpr hit))
  have same (a : Axis) (ne : a≠d) (s : Bool) : size b a s=size g a s:=by
    apply congrArg List.sum
    apply List.map_congr_left
    intro z _
    exact congrArg Bool.toNat (other hu hw ne z)
  have v:=balance hu hw
  change size g d (p d)+direction u d=size b d (p d) ∧
     size b d (!(p d))+direction w d=size g d (!(p d)) at v
  refine ⟨b,safeB,?_,?_⟩
  · intro a
    have x:=split b a (p a)
    have y:=split g a (p a)
    by_cases eq:a=d
    · subst a;omega
    · have q:=same a eq (p a)
      have t:=same a eq (!(p a))
      omega
  · have nd:axes.Nodup:=by decide +kernel
    have mem:∀ a:Axis,a∈axes:=by decide +kernel
    have lower:size b d (!(p d))<size g d (!(p d)):=by omega
    exact scoreDrop d axes _ _ (mem d) nd lower (fun a n=>same a n _)

theorem representative (g : Graph) (sq : free g) (p : Axis→Bool) :
    ∃ b, free b ∧ (∀ d,direction b d=direction g d) ∧ strict b p:=by
  classical
  have go (n : Nat) : ∀ a : Graph, free a → (∀ d,direction a d=direction g d) →
    score a p=n → ∃ b : Graph,free b ∧ (∀ d,direction b d=direction g d) ∧ strict b p:=by
    induction n using Nat.strongRecOn with
    | ind n ih=>
      intro a ha counts val
      by_cases h:strict a p
      · exact ⟨a,ha,counts,h⟩
      · have witness : ∃ b, free b ∧ (∀ d,direction b d=direction a d) ∧ score b p<n :=by
          apply Classical.byContradiction
          intro no
          refine h (fun d large u marksU pos=>?_ )
          apply Nat.lt_of_not_ge
          intro bad
          obtain ⟨b,s,c,r⟩:=improve a ha p d large u marksU pos bad
          exact no ⟨b,s,c,by omega⟩
        obtain ⟨b,s,c,r⟩:=witness
        exact ih _ r b s (fun d=>(c d).trans (counts d)) rfl
  exact go _ g sq (fun _=>rfl) rfl

theorem existsIff (v : Axis→Nat) (p : Axis→Bool) :
    (∃ g,free g ∧ ∀ d,direction g d=v d) ↔
    ∃ b,free b ∧ (∀ d,direction b d=v d) ∧ strict b p:=by
  constructor
  · rintro ⟨g,h,e⟩
    obtain ⟨b,u,f,t⟩:=representative g h p
    exact ⟨b,u,fun d=>(f d).trans (e d),t⟩
  · rintro ⟨b,u,f,_⟩;exact ⟨b,u,f⟩

#print axioms representative
#print axioms existsIff

/-- In even dimension this translation switches only column d's site parity. -/
def atSite (d : Axis) (x : Nat) := x ^^^ (255 ^^^ 2^d.val)
def relabel (d : Axis) (k : Nat) := addr (atSite d (k/8)) ⟨k%8, by omega⟩
def reflect (g : Graph) (d : Axis) : Graph := fun k=>g (relabel d k)

private theorem address (x : Fin 256) (d a : Axis) :
    relabel d (addr x.val a)=addr (atSite d x.val) a := by native_decide +revert
private theorem site (x : Fin 256) (d a : Axis) :
    atSite d x.val<256 ∧ step x.val a<256 ∧
      atSite d (step x.val a)=step (atSite d x.val) a:=by native_decide +revert
theorem freeMirror (g : Graph) (sq : free g) (d : Axis) : free (reflect g d):=by
  intro x hx a b ab v
  obtain ⟨u,xa,ca⟩:=site ⟨x,hx⟩ d a
  obtain ⟨_,xb,cb⟩:=site ⟨x,hx⟩ d b
  have turn (z : Nat) (hz : z<256) (j : Axis) :
      on (reflect g d) z j=on g (atSite d z) j:=
    congrArg g (address ⟨z,hz⟩ d j)
  rw [turn x hx a,turn x hx b,turn _ xa b,turn _ xb a,ca,cb] at v
  exact sq _ u a b ab v
private theorem perm (d a : Axis) (s : Bool) :
    ((group a s).map (fun x=>relabel d (addr x a))).Perm
      ((group a (if a=d then !s else s)).map (fun x=>addr x a)) := by native_decide +revert
theorem sizeMirror (g : Graph) (d a : Axis) (s : Bool) :
    size (reflect g d) a s = size g a (if a=d then !s else s):= by
  have totals {l k : List Nat} (h : l.Perm k) : l.sum=k.sum := by
    induction h with
    | nil=>rfl
    | cons x h ih=>simp only [List.sum_cons,ih]
    | swap x y z=>simp only [List.sum_cons];omega
    | trans _ _ a b=>exact a.trans b
  have eq:=totals ((perm d a s).map (fun k=>(g k).toNat))
  simpa only [size,tot,on,reflect,List.map_map,Function.comp_def] using eq
theorem dirMirror (g : Graph) (d a : Axis) : direction (reflect g d) a=direction g a :=by
  have f:=split (reflect g d) a true
  have h:=split g a true
  rw [sizeMirror,sizeMirror] at f
  by_cases eq:a=d <;> simp only [eq, ↓reduceIte,Bool.not_true,Bool.not_false] at * <;> omega

def strong (g : Graph) (p : Axis→Bool) : Prop :=
  strict g p ∧ (∀ d, size g d (!(p d))≤size g d (p d)) ∧
   ∀ d, 64≤direction g d → ∀ u, marks g u d (!(p d)) false →
    size g d (p d)<size g d (!(p d))+direction u d →
    direction u d < direction (neighbors g u d) d

private theorem less (g b : Graph) (p : Axis→Bool) (d : Axis)
    (small : size b d (!(p d))<size g d (!(p d)))
    (same : ∀ a, a≠d → ∀ s,size b a s=size g a s) : score b p<score g p:=by
  have nd:axes.Nodup:=by decide +kernel
  have mem:∀ a:Axis,a∈axes:=by decide +kernel
  exact scoreDrop d axes _ _ (mem d) nd small (fun a n=>same a n _)

theorem atMin (g : Graph) (sq : free g) (p : Axis→Bool)
    (optimal : ∀ b, free b → (∀ a,direction b a=direction g a) → score g p≤score b p) :
    strong g p := by
  refine ⟨?_,?_,?_⟩
  · intro d large u h pos
    apply Nat.lt_of_not_ge
    intro bad
    obtain ⟨b,s,c,r⟩:=improve g sq p d large u h pos bad
    have:=optimal b s c
    omega
  · intro d
    apply Nat.le_of_not_gt
    intro bad
    have:=optimal (reflect g d) (freeMirror g sq d) (dirMirror g d)
    have q:score (reflect g d) p<score g p:=by
      apply less g _ p d
      · simpa only [sizeMirror, ↓reduceIte,Bool.not_not] using bad
      · intro a ne s; rw [sizeMirror, if_neg ne]
    omega
  · intro d large u hu gain
    apply Nat.lt_of_not_ge
    intro bad
    obtain ⟨w,hw,m,cover⟩:=pad hu large (direction u d-direction (neighbors g u d) d)
       (neighbors g u d) (opposite hu) (by omega)
    let b:=flip g u w
    have ok:free b:=safe sq hu hw (fun k hit=>cover k ((memN ..).mpr hit))
    have same (a : Axis) (ne : a≠d) (s : Bool) : size b a s=size g a s:=by
      apply congrArg List.sum
      apply List.map_congr_left
      intro z _
      exact congrArg Bool.toNat (other hu hw ne z)
    have v:=balance hu hw
    simp only [Bool.not_not] at v
    change size g d (!(p d))+direction u d=size b d (!(p d)) ∧
       size b d (p d)+direction w d=size g d (p d) at v
    have counts (a : Axis) : direction (reflect b d) a=direction g a :=by
      rw [dirMirror]
      have x:=split b a (p a)
      have y:=split g a (p a)
      by_cases eq:a=d
      · subst a;omega
      · have q:=same a eq (p a)
        have t:=same a eq (!(p a))
        omega
    have val:=optimal (reflect b d) (freeMirror b ok d) counts
    have q:score (reflect b d) p<score g p:=by
      apply less g _ p d
      · simp only [sizeMirror, ↓reduceIte,Bool.not_not];omega
      · intro a ne s; rw [sizeMirror, if_neg ne];exact same a ne s
    omega

theorem strongIff (v : Axis→Nat) (p : Axis→Bool) :
    (∃ g,free g ∧ ∀ d,direction g d=v d) ↔
    ∃ b,free b ∧ (∀ d,direction b d=v d) ∧ strong b p:=by
  classical
  constructor
  · rintro ⟨g,h,e⟩
    have go (n : Nat) : ∀ a : Graph, free a → (∀ d,direction a d=v d) →
          score a p=n → ∃ b : Graph,free b ∧ (∀ d,direction b d=v d) ∧ strong b p:=by
      induction n using Nat.strongRecOn with
      | ind n ih=>
        intro a ha counts val
        by_cases better:∃ b,free b ∧ (∀ d,direction b d=v d) ∧ score b p<n
        · obtain ⟨b,s,c,r⟩:=better
          exact ih _ r b s c rfl
        · refine ⟨a,ha,counts,atMin a ha p ?_⟩
          intro b s q
          apply Nat.le_of_not_gt
          intro rise
          exact better ⟨b,s,fun d=>(q d).trans (counts d),by omega⟩
    exact go _ g h e rfl
  · rintro ⟨b,s,c,_⟩;exact ⟨b,s,c⟩

#print axioms strongIff
end Strict75
