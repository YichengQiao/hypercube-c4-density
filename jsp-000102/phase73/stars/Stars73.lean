import Full62

namespace Stars73
open Full62

abbrev Mask := Nat → Bool
def hits (T : Mask) (x : Nat) (i : Axis) := T x || T (step x i)
def splice (g h : Graph) (N T : Mask) : Graph := fun e =>
  let i : Axis := ⟨e%8, by omega⟩
  if N i.val then (if hits T (e/8) i then false else g e) else h e

private theorem twice (x : Nat) (i : Axis) : step (step x i) i=x := by
  simp [step,Nat.xor_assoc]
private theorem comm (x : Nat) (i j : Axis) : step (step x i) j=step (step x j) i := by
  simp [step,Nat.xor_assoc,Nat.xor_comm (2^i.val) (2^j.val)]

theorem spliceOn (g h : Graph) (N T : Mask) (x : Nat) (i : Axis) :
  on (splice g h N T) x i =
    if N i.val then (if hits T x i then false else on g x i) else on h x i := by
  have a : addr x i % 8=i.val := by unfold addr; have := i.isLt; omega
  have b : addr x i / 8=min x (step x i) := by unfold addr;have := i.isLt;omega
  have c : hits T (min x (step x i)) i=hits T x i := by
    by_cases hx : x ≤ step x i
    · rw [Nat.min_eq_left hx]
    · rw [Nat.min_eq_right (by omega)]
      simp [hits,twice,Bool.or_comm]
  simp only [on,splice,a,b,c]

def away (g h : Graph) (N T : Mask) : Prop :=
  ∀ x i,N i.val=false → hits T x i=false → on h x i=on g x i

def insideFree (h : Graph) (N : Mask) : Prop :=
  ∀ x<256, ∀ i j : Axis,i≠j → N i.val=false → N j.val=false →
  ¬ (on h x i=true ∧ on h x j=true ∧ on h (step x i) j=true ∧ on h (step x j) i=true)

private theorem outer (g h : Graph) (N T : Mask) (x : Nat) (i : Axis)
    (hn : N i.val=true) (yes : on (splice g h N T) x i=true) :
    on g x i=true ∧ T x=false ∧ T (step x i)=false := by
  rw [spliceOn,hn] at yes
  cases ht : T x <;> cases hu : T (step x i) <;> simp_all [hits]

private theorem mixed (g h : Graph) (N T : Mask) (ok : free g)
    (out : away g h N T) (x : Nat) (hx : x<256) (i j : Axis) (ij : i≠j)
    (a : N i.val=true) (b : N j.val=false)
    (p : on (splice g h N T) x i=true) (q : on (splice g h N T) x j=true)
    (r : on (splice g h N T) (step x i) j=true)
    (s : on (splice g h N T) (step x j) i=true) : False := by
  obtain ⟨p',l,m⟩:=outer g h N T x i a p
  obtain ⟨s',n,o⟩:=outer g h N T (step x j) i a s
  have u:=out x j b (by simp [hits,l,n])
  have v:=out (step x i) j b (by simp [hits,m,comm x i j,o])
  simp [spliceOn,b,u,v] at q r
  exact ok x hx i j ij ⟨p',q,r,s'⟩

theorem spliceFree (g h : Graph) (N T : Mask) (ok : free g)
    (good : insideFree h N) (out : away g h N T) : free (splice g h N T) := by
  intro x hx i j ij ⟨p,q,r,s⟩
  cases a : N i.val <;> cases b : N j.val
  · simp [spliceOn,a,b] at p q r s
    exact good x hx i j ij a b ⟨p,q,r,s⟩
  · exact mixed g h N T ok out x hx j i (Ne.symm ij) b a q p s r
  · exact mixed g h N T ok out x hx i j ij a b p q r s
  · exact ok x hx i j ij ⟨(outer _ _ _ _ _ _ a p).1,(outer _ _ _ _ _ _ b q).1,
          (outer _ _ _ _ _ _ b r).1,(outer _ _ _ _ _ _ a s).1⟩

/-- Count each physical edge once, from its even endpoint. -/
def sumEven (f : Nat → Axis → Nat) :=
  total (shore false) fun x=>total axes (f x)
def size (g : Graph) := sumEven fun x i=>(on g x i).toNat
def marks (g : Graph) (N T : Mask) (b : Bool) (x : Nat) (i : Axis) :=
  if N i.val=b ∧ hits T x i=true then (on g x i).toNat else 0
def cost (g : Graph) (N T : Mask) := sumEven (marks g N T true)
def interests (g : Graph) (N T : Mask) := sumEven (marks g N T false)
def Upper683 := ∀ g : Graph, free g → size g≤683

private theorem sumAdd (f k : Nat→Axis→Nat) :
    sumEven (fun x i=>f x i + k x i)=sumEven f+sumEven k := by
  simp only [sumEven,Full62.add]

theorem accounting (g h : Graph) (N T : Mask) (out : away g h N T) :
  size (splice g h N T) + interests g N T + cost g N T =
    size g + interests h N T := by
  unfold size interests cost
  rw [←sumAdd,←sumAdd,←sumAdd]
  apply congrArg sumEven
  funext x i
  cases hn : N i.val <;> cases ht : hits T x i
  · simp [spliceOn,marks,hn,ht,out x i hn ht]
  all_goals simp [spliceOn,marks,hn,ht,Nat.add_comm]

/-- Valid for arbitrary sets of vertices, even when some interior stars overlap. -/
theorem improvement (bound : Upper683) (g h : Graph) (N T : Mask)
    (ok : free g) (extremal : size g=683)
    (good : insideFree h N) (out : away g h N T) :
    interests h N T ≤ interests g N T + cost g N T := by
  have u:=bound _ (spliceFree g h N T ok good out)
  have v:=accounting g h N T out
  omega

def sep (N T : Mask) (b : Bool) : Prop :=
  ∀ x i, N i.val=b → T x=true → T (step x i)=false

def valAt (g : Graph) (N T : Mask) (b : Bool) (x : Nat) (i : Axis) :=
  if N i.val=b ∧ T x=true then (on g x i).toNat else 0
def arm (g : Graph) (N : Mask) (b : Bool) (x : Nat) :=
  total axes (fun i=>if N i.val=b then (on g x i).toNat else 0)
def starSum (g : Graph) (N T : Mask) (b : Bool) :=
  total (shore false) (fun x=>if T x then arm g N b x else 0) +
  total (shore true) (fun x=>if T x then arm g N b x else 0)

private theorem collapse (g : Graph) (N T : Mask) (b : Bool) (x : Nat) :
    total axes (valAt g N T b x) = if T x then arm g N b x else 0 := by
  unfold valAt
  cases T x <;> simp [arm,Full62.const]

private theorem across (f : Nat→Axis→Nat) :
    sumEven (fun x i=>f (step x i) i)=total (shore true) (fun x=>total axes (f x)) := by
  unfold sumEven
  rw [swapTotals,swapTotals (shore true)]
  apply totalCong
  intro i _
  exact along (fun x=>f x i) false i

theorem toStars (g : Graph) (N T : Mask) (b : Bool) (disjoint : sep N T b) :
    sumEven (marks g N T b)=starSum g N T b := by
  have eq : marks g N T b=(fun x i=>valAt g N T b x i + valAt g N T b (step x i) i) := by
    funext x i
    by_cases e : N i.val=b
    · cases t : T x
      · simp [marks,hits,valAt,e,t,same]
      · have u:=disjoint x i e t
        simp [marks,hits,valAt,e,t,u]
    · simp [marks,valAt,e]
  rw [eq,sumAdd,across]
  simp only [starSum,sumEven,collapse]

theorem subsetRule (bound : Upper683) (g h : Graph) (N T : Mask)
    (ok : free g) (extremal : size g=683)
    (good : insideFree h N) (out : away g h N T) (disjoint : sep N T false) :
    starSum h N T false ≤ starSum g N T false + cost g N T := by
  simpa only [interests,toStars h N T false disjoint,toStars g N T false disjoint]
    using improvement bound g h N T ok extremal good out
#print axioms subsetRule

def single (x : Nat) : Mask := fun y=>decide (y=x)

private theorem singleSep (x : Nat) (N : Mask) (b : Bool) : sep N (single x) b := by
  intro y i _ a
  have eq : y=x := of_decide_eq_true a
  subst y
  simp only [single,decide_eq_false_iff_not]
  intro eq
  have k : (x ^^^ (step x i))=(x ^^^ x) := congrArg (fun z=>x ^^^ z) eq
  simp [step,←Nat.xor_assoc] at k
  exact (Nat.ne_of_gt (Nat.pow_pos (by decide : 0<2))) k

private theorem oneTotal (xs : List Nat) (f : Nat→Nat) (x : Nat) (nd : xs.Nodup) :
    total xs (fun y=>if single x y then f y else 0) = if x∈xs then f x else 0 := by
  induction xs with
  | nil => simp [total]
  | cons y ys ih =>
    change (if single x y then f y else 0) + total ys _ = _
    rw [ih (List.nodup_cons.mp nd).2]
    by_cases e : y=x
    · subst y; simp [single,(List.nodup_cons.mp nd).1]
    · simp [single,e,Ne.symm e]

theorem oneStar (g : Graph) (N : Mask) (b : Bool) (x : Nat) (hx : x<256) :
    sumEven (marks g N (single x) b)=arm g N b x := by
  rw [toStars _ _ _ _ (singleSep x N b)]
  have nd (a : Bool) : (shore a).Nodup:=List.Pairwise.filter _ List.nodup_range
  unfold starSum
  rw [oneTotal _ _ _ (nd false),oneTotal _ _ _ (nd true)]
  cases k : parity x <;> simp [shore,k,hx]

theorem singleRule (bound : Upper683) (g h : Graph) (N : Mask) (x : Nat)
    (hx : x<256) (ok : free g) (extremal : size g=683)
    (good : insideFree h N) (out : away g h N (single x)) :
    arm h N false x ≤ arm g N false x + arm g N true x := by
  have e:=improvement bound g h N (single x) ok extremal good out
  unfold interests cost at e
  simpa only [oneStar _ _ _ _ hx] using e
#print axioms singleRule
end Stars73

