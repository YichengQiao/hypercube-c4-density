import Final73
namespace Move74
open Full62 QuarterCuts69 Light71 Physical66 Boundary69
set_option maxHeartbeats 2000000

def write (g : Graph) (d : Axis) (x : Nat) (b : Bool) : Graph :=
  fun k=>if k=addr x d then b else g k

def sideFree (g : Graph) (i : Axis) (s : Bool) :=
  ∀ x<256, x.testBit i.val=s → ∀ a b : Axis, a≠b → a≠i → b≠i →
   ¬(on g x a=true ∧ on g x b=true ∧ on g (step x a) b=true ∧ on g (step x b) a=true)

theorem off (g : Graph) (d a : Axis) (x y : Nat) (v : Bool) (ne : a≠d) :
    on (write g d x v) y a=on g y a := by
  have q : addr y a≠addr x d := by
    unfold addr
    have :=a.isLt
    have :=d.isLt
    have : a.val≠d.val :=fun e=>ne (Fin.ext e)
    omega
  simp [on,write,q]

private theorem twice (x : Nat) (i : Axis) : step (step x i) i=x := by
  simp [step,Nat.xor_assoc]
private theorem commute (x : Nat) (a b : Axis) : step (step x a) b=step (step x b) a := by
  simp only [step,Nat.xor_assoc]; rw [Nat.xor_comm (2^a.val)]
private theorem mate (x y : Nat) (d : Axis) (eq : addr x d=addr y d) :
    x=y ∨ x=step y d := by
  unfold addr at eq
  by_cases a : x≤step x d <;> by_cases b : y≤step y d
  · left;omega
  · right;omega
  · have p : step x d=y:=by omega
    right;rw [←p,twice]
  · have p : step x d=step y d:=by omega
    left
    have h:=congrArg (fun u=>step u d) p
    simpa only [twice] using h

theorem facts (x : Fin 256) (i d : Axis) (ne : i≠d) :
    step x.val i<256 ∧ (step x.val i).testBit i.val= !(x.val.testBit i.val) ∧
      (step x.val i).testBit d.val=x.val.testBit d.val := by native_decide +revert

def qualifies (g : Graph) (i d : Axis) (s : Bool) (x : Nat) :=
  x<256 ∧ x.testBit d.val=false ∧ x.testBit i.val=s ∧
    on g x d=false ∧ sideFree (write g d x true) i s

def swap (g : Graph) (d : Axis) (x y : Nat) := write (write g d x true) d y false

theorem preserves (g : Graph) (ok : free g) (i d : Axis) (ne : i≠d)
    (s : Bool) (x y : Nat) (good : qualifies g i d s x)
    (cut : on (swap g d x y) (step x i) d=false) : free (swap g d x y) := by
  let r:=swap g d x y
  have add (u : Nat) (a : Axis) (q : on r u a=true) : on (write g d x true) u a=true := by
    unfold r swap on write at q
    by_cases e:addr u a=addr y d
    · simp [e] at q
    · simpa [e,on,write] using q
  have origin (u : Nat) (a : Axis) (q : on r u a=true) :
      on g u a=true ∨ (a=d ∧ (u=x ∨ u=step x d)) := by
    have t:=add u a q
    by_cases same:a=d
    · subst a
      by_cases e:addr u d=addr x d
      · exact .inr ⟨rfl,mate u x d e⟩
      · left;simpa [on,write,e] using t
    · exact .inl ((off g d a x u true same) ▸ t)
  have far (u : Nat) (a : Axis) (no : u.testBit i.val≠s) (q : on r u a=true) : on g u a=true := by
    rcases origin u a q with h|⟨_,e|e⟩
    · exact h
    · exact (no (e ▸ good.2.2.1)).elim
    · have hh:=(facts ⟨x,good.1⟩ d i (Ne.symm ne)).2.2
      exact (no (by rw [e,hh,good.2.2.1])).elim
  have old (u : Nat) (a : Axis) (q : on r u a=true)
      (other : on r (step u i) a=true) : on g u a=true := by
    rcases origin u a q with t|⟨e,j⟩
    · exact t
    subst a
    change on r (step x i) d=false at cut
    rcases j with same|same
    · rw [same,cut] at other;contradiction
    · rw [same,commute,Full62.same,cut] at other;contradiction
  have normal (u : Nat) (q : on r u i=true) : on g u i=true :=
    (origin u i q).resolve_right (fun hh=>ne hh.1)
  intro u hu a b ab ⟨v,w,c,f⟩
  by_cases ai:a=i
  · subst a
    exact ok u hu i b ab ⟨normal _ v,old u b w c,old _ b c (by rw [twice];exact w),normal _ f⟩
  by_cases bi:b=i
  · subst b
    exact ok u hu a i ab ⟨old u a v f,normal _ w,normal _ c,old _ a f (by rw [twice];exact v)⟩
  by_cases near:u.testBit i.val=s
  · exact good.2.2.2.2 u hu near a b ab ai bi ⟨add _ _ v,add _ _ w,add _ _ c,add _ _ f⟩
  · have sa:=(facts ⟨u,hu⟩ a i ai).2.2
    have sb:=(facts ⟨u,hu⟩ b i bi).2.2
    exact ok u hu a b ab ⟨far _ _ near v,far _ _ near w,
      far _ _ (by rw [sa];exact near) c,far _ _ (by rw [sb];exact near) f⟩

#print axioms preserves
end Move74
