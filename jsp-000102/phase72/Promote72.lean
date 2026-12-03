import NoTwelve72
namespace Promote72
open Full62 Frame72 Charge72 Joint72 Light71 NoTwelve72
set_option maxRecDepth 12000
set_option maxHeartbeats 2000000

def add (g : Graph) (h i : Axis) (s : Bool) (x : Nat) : Graph :=
  fun k=>if k=addr (move i s x) h then true else g k

theorem off (g : Graph) (h i : Axis) (s : Bool) (x u : Nat) (j : Axis) (ne : j≠h) :
    on (add g h i s x) u j = on g u j := by
  have diff : addr u j ≠ addr (move i s x) h := by
    unfold addr
    have := j.isLt; have := h.isLt
    have neq : j.val≠h.val := fun eq => ne (Fin.ext eq)
    omega
  simp only [on,add,diff,↓reduceIte]

private theorem recover (h i : Axis) (hi : h≠i) (s : Bool) (u : Fin 256)
    (a : u.val.testBit h.val=false) (b : u.val.testBit i.val=false) :
    move i s ((addr (move i s u.val) h)/8)=u.val := by native_decide +revert

private theorem address (h i : Axis) (hi : h≠i) (s : Bool) (u : Nat) (hu : u∈pairBase h i) :
    move i s ((addr (move i s u) h)/8)=u := by
  obtain ⟨v,a⟩:=List.mem_filter.mp hu
  obtain ⟨w,b⟩:=List.mem_filter.mp v
  have small:=List.mem_range.mp w
  apply recover h i hi s ⟨u,small⟩
  · simpa using a
  · simpa using b

def flag (f : Mask) (a : Nat) := fun x=>if x=a then true else f x

private theorem update (g : Graph) (h i : Axis) (hi : h≠i) (s : Bool)
    (a : Nat) (ha : a∈pairBase h i) (u : Nat) (hu : u∈pairBase h i) :
    bit (add g h i s a) h (move i s) u = flag (bit g h (move i s)) a u := by
  unfold bit on add flag
  by_cases eq:u=a
  · simp [eq]
  · have de : addr (move i s u) h ≠ addr (move i s a) h := by
      intro he
      have p:=address h i hi s u hu
      rw [he,address h i hi s a ha] at p
      exact eq p.symm
    simp [de,eq]

private theorem plus (l : List Nat) (nd : l.Nodup) (a : Nat)
    (f : Mask) (z : f a=false) (ha : a∈l) : weight l (flag f a)=weight l f+1 := by
  induction l with
  | nil=>simp at ha
  | cons x l ih =>
    have hp:=List.nodup_cons.mp nd
    change (flag f a x).toNat+weight l (flag f a)=(f x).toNat+weight l f+1
    by_cases q:x=a
    · subst x
      have eq : weight l (flag f a)=weight l f := by
        unfold weight
        apply congrArg List.sum
        apply List.map_congr_left
        intro v m
        have ne : v≠a := fun h => hp.1 (h ▸ m)
        simp [flag,ne]
      rw [eq,z]
      simp [flag];omega
    · have inside : a∈l := (List.mem_cons.mp ha).resolve_left (Ne.symm q)
      have e : flag f a x=f x := by simp [flag,q]
      rw [e,ih hp.2 inside]
      omega

private theorem count (g : Graph) (h i : Axis) (hi : h≠i) (s : Bool)
    (a : Nat) (ha : a∈pairBase h i) (h0 : bit g h (move i s) a=false) :
    Boundary69.joins (add g h i s a) i h s = Boundary69.joins g i h s+1 := by
  rw [←side _ _ _ hi,←side _ _ _ hi,←plus (pairBase h i) ((List.nodup_range.filter _).filter _) _ _ h0 ha]
  unfold weight
  apply congrArg List.sum
  apply List.map_congr_left
  intro b hb
  exact congrArg Bool.toNat (update g h i hi s a ha b hb)

private theorem sameRel (g : Graph) (h i : Axis) (s : Bool) (a : Nat)
    (p q : Axis) (turn : Nat → Nat) (incl : p=h ∨ q=h) (b c : Nat)
    (r : common (add g h i s a) p q turn b c) : common g p q turn b c := by
  obtain ⟨j,ne,u,d,v,l,k⟩:=r
  have jh : j≠h := by
    rcases incl with e|e
    · exact e ▸ Ne.symm ne
    · exact e ▸ Ne.symm u
  rw [off _ _ _ _ _ _ _ jh] at l k
  exact ⟨j,ne,u,d,v,l,k⟩

private theorem cols (g : Graph) (h i : Axis) (s : Bool) (a : Nat)
    (d : Axis) (ne : d≠h) : Physical66.direction (add g h i s a) d=Physical66.direction g d := by
  unfold Physical66.direction
  simp only [off g h i s a _ d ne]

private theorem ordinary (g : Graph) (h i : Axis) (s : Bool) (a : Nat) :
    interior (add g h i s a) h i s = interior g h i s := by
  unfold interior Transfer63.tot
  apply congrArg List.sum
  apply List.map_congr_left
  intro d mem
  have ne : d≠h := (show d≠h ∧ d≠i by simpa [away] using (List.mem_filter.mp mem).2).1
  simp only [Boundary69.joins,off g h i s a _ d ne]

/-- A real 51-edge side cannot be completed locally to 52 designated edges.
    The opposite site can be disabled without losing the required 36. -/
theorem maximal51 (cube : Quarter69.UpperInputs) (wide : WideUpper)
    (high : Paper72.Coverage) (low : Residual)
    (g : Graph) (sq : free g) (h i j : Axis) (ne : h≠i ∧ h≠j ∧ i≠j) (s : Bool)
    (prof : Paper70.ProfileA g h) (picked : Boundary69.joins g i h s=51)
    (a : Nat) (ha : a∈pairBase h i) (missing : bit g h (move i s) a=false) :
    ¬partialFree (add g h i s a) h i s := by
  intro freeSide
  have hi:=ne.1
  let b:=add g h i s a
  have ord:=ordinary g h i s a
  have d : horizontalData b h i s :=
    ⟨hi,freeSide,by rw [show b=add g h i s a from rfl,count g h i hi s a ha missing,picked],
      fun k kh _ => (cols _ _ _ _ _ k kh).trans (prof.2 k kh)⟩
  let x:=bit g i (move h false)
  let y:=bit g i (move h true)
  let z:=bit g h (move i (!s))
  have nd : (pairBase h i).Nodup := (List.nodup_range.filter _).filter _
  have leg : legal (board b h i s) 85 x y (disable z a) := by
    refine ⟨?_,?_,?_,?_,?_,?_⟩
    · intro u hu
      have eq:=update g h i hi s a ha u hu
      have v:=square g sq h i hi s u hu
      by_cases same:a=u
      · simp [inter,both,disable,same]
      · simpa [inter,both,board,b,eq,flag,same,Ne.symm same,disable,x,y,z] using v
    · intro u v r hit
      exact independent g sq i h _ u v (sameRel g h i s a _ _ _ (Or.inr rfl) u v r) hit
    · intro u v r hit
      exact independent g sq i h _ u v (sameRel g h i s a _ _ _ (Or.inr rfl) u v r) hit
    · intro u v r hit
      by_cases same : a=u
      · simp [disable,same] at hit
      by_cases other : a=v
      · simp [disable,other]
      simp only [disable,same,other,↓reduceIte] at hit ⊢
      exact independent g sq h i _ u v (sameRel g h i s a _ _ _ (Or.inl rfl) u v r) hit
    · simp only [board,x,y,across g h i hi,prof.2 i (Ne.symm hi),Nat.le_refl]
    · have f:=sideTotal g h i hi s
      have l:=sideTotal g h i hi (!s)
      have m:=sumHoles g h i hi s
      have h88:=prof.1
      have w : weight (pairBase h i) z = Boundary69.joins g i h (!s) := side g h i hi (!s)
      have o:=one (pairBase h i) nd a z
      change 36≤weight (pairBase h i) (disable z a)
      omega
  have first:=ShoreLower69.floor cube g sq h i j s false ne prof.2
  rw [←interior_eq_shore g h i j s false ne] at first
  have ceil:=wide g sq h i hi s (by omega)
  change interior b h i s=interior g h i s at ord
  have never (k : Nat) (r : Paper72.Reduction (board b h i s) 85 k) : False :=
    Paper72.noExpansion r nd _ _ _ leg
  rcases (show interior b h i s=248 ∨ interior b h i s=247 ∨ interior b h i s=246 by omega) with u|u|u
  · exact never 0 (high.full b h i s d u)
  · exact never 1 (high.one b h i s d u)
  · by_cases more:Paper72.augmentable b h i s
    · exact never 2 (high.two b h i s d u more)
    · exact never 0 (.done (low b h i s d u more))
#print axioms maximal51
end Promote72
