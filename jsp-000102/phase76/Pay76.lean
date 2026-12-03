import Problem76
namespace Problem76.Instance
open Core75 Fold75 Degree75 Repair75 Edge76 Budget76
set_option maxHeartbeats 1500000
set_option maxRecDepth 5000

def target (x:Nat)(i j:Axis)(e:Key) :=
  e=slot x j ∨ e=slot (step x i) j ∨ e=slot (step x j) i
theorem tag (x:Nat)(i j l:Axis)(e:Key)(ji:j≠i)(li:l≠i)
    (u:target x i j e)(v:target x i l e):j=l:=by
  have back (q:slot (step x j) i=slot (step x l) i):j=l:=by
    obtain ⟨_,z|z⟩:=points _ _ _ _ q
    · exact Sites75.inject _ _ _ z
    · have h:=congrArg (fun t=>t.testBit i.val) z
      simp only [bit,Edge76.stay x j i ji,Edge76.stay x l i li] at h
      cases p:x.testBit i.val <;>simp [p] at h
  rcases u with u|u|u <;>rcases v with v|v|v
  all_goals first
   | exact back (u.symm.trans v)
   | have q:=congrArg Prod.fst (u.symm.trans v);simp only [slot] at q;first | exact q | exact (ji q).elim | exact (li q.symm).elim

theorem forces (p:Instance)(c:p.cut x i)(u:p.overlap x i b):p.E (step x b) i=true:=by
  have a:=p.odd x (List.mem_range.mp c.1) i b (Ne.symm u.1) c.2.1 u.2.1
  change even (p.E x i,p.E (step x b) i,p.E x b,p.E (step x i) b)=false at a
  cases z:p.E (step x b) i <;>simp [even,u.2.2.1,u.2.2.2,z,c.2.2.2] at *

def payer (p:Instance)(x:Nat)(i b:Axis):Key:=
  if on p.g x b=false then slot x b else
  if on p.g (step x i) b=false then slot (step x i) b else slot (step x b) i

theorem aimed (p:Instance)(x:Nat)(i b:Axis):target x i b (p.payer x i b):=by
  unfold payer target
  split
  · exact .inl rfl
  split
  · exact .inr (.inl rfl)
  · exact .inr (.inr rfl)

theorem buys (p:Instance)(c:p.cut x i)(u:p.overlap x i b):p.buy (p.payer x i b):=by
  have go (t:Nat)(ht:t∈V)(d:Axis)(v:p.E t d=true)(no:on p.g t d=false):
      p.buy (slot t d):=by
    refine ⟨good _ _ ht,?_⟩
    change on p.r t d=true at v
    simp [get,extra,no,v]
  unfold payer
  split
  · exact go _ c.1 _ u.2.2.1 (by assumption)
  split
  · exact go _ (small _ _ c.1) _ u.2.2.2 (by assumption)
  · refine go _ (small _ _ c.1) _ (p.forces c u) ?_
    have t:=p.sq x (List.mem_range.mp c.1) i b (Ne.symm u.1)
    cases z:on p.g (step x b) i <;>simp_all [c.2.2.1]

def paid (p:Instance)(x:Nat)(i:Axis)(e:Key):=
   ∃b,p.overlap x i b ∧ e=p.payer x i b
def tally (p:Instance)(x:Nat)(i:Axis)(e:Key):=
   total axes (fun b=>single (p.payer x i b) (p.hit x i b) e)

theorem absent (p:Instance)(h:¬p.paid x i e):p.tally x i e=0:=by
  have z(b:Axis):single (p.payer x i b) (p.hit x i b) e=0:=by
    by_cases a:p.overlap x i b
    · have t:e≠p.payer x i b:=fun r=>h ⟨b,a,r⟩
      simp [single,t]
    · simp [single,hit,a]
  simp [tally,z,const]

theorem once (p:Instance)(h:p.paid x i e):p.tally x i e=1:=by
  obtain ⟨b,a,q⟩:=h
  have z(j:Axis):single (p.payer x i j) (p.hit x i j) e=if j=b then 1 else 0:=by
    by_cases s:j=b
    · subst j;simp [single,hit,a,q]
    by_cases u:p.overlap x i j
    · have t:e≠p.payer x i j:=fun r=>s (tag x i j b e u.1 a.1
           (by rw [r];exact p.aimed _ _ _) (by rw [q];exact p.aimed _ _ _))
      simp [single,t,s]
    · simp [single,s,hit,u]
  unfold tally
  simp only [z]
  rw [pick axes Sites75.nodup,if_pos (Sites75.member b)]

theorem flow (p:Instance)(c:p.cut x i):sum (p.tally x i)=p.arms x i:=by
  have z (j:Axis):sum (single (p.payer x i j) (p.hit x i j))=p.hit x i j:=by
    by_cases u:p.overlap x i j
    · exact singles _ (p.buys c u).1 _
    · simp [hit,u,single,sum,const]
  have sw (f:Axis→Key→Nat) : sum (fun t=>total axes fun j=>f j t)=total axes (fun j=>sum (f j)):=by
    unfold sum
    have k (b:Axis):total (lower b) (fun x=>total axes fun j=>f j (b,x))=
        total axes (fun j=>total (lower b) fun x=>f j (b,x)):=swapTotals _ _ _
    simp only [k];rw [swapTotals]
  unfold tally arms
  rw [sw]
  exact totalCong _ _ _ (fun j _=>z j)

theorem pays (p:Instance)(c:p.cut x i):p.arms x i≤p.a ∧
    (p.arms x i=p.a → ∀ e,p.buy e→p.paid x i e):=by
  let f:=w (extras p.g p.r)
  have v:sum f=p.a:=rfl
  have cover (e:Key)(_:valid e):p.tally x i e≤f e:=by
    by_cases h:p.paid x i e
    · rw [p.once h]
      obtain ⟨b,u,q⟩:=h
      have z: value (extras p.g p.r) e=true:=by rw [q];exact (p.buys c u).2
      simp [f,w,z]
    · rw [p.absent h];omega
  have h:=le _ _ cover
  rw [v,p.flow c] at h
  refine ⟨h,?_⟩
  intro u e b
  by_cases hit:p.paid x i e
  · exact hit
  have t:=le (fun z=>p.tally x i z+single e 1 z) f (by
    intro z hz;by_cases m:z=e
    · subst z;simp [p.absent hit,single,f,w,b.2]
    · simpa only [single,if_neg m,Nat.add_zero] using cover z hz)
  rw [Edge76.plus,singles e b.1,p.flow c,v,u] at t
  omega
#print axioms pays
end Problem76.Instance
