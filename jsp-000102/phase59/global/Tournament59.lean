import TournamentSlots59
namespace Tournament59
open Triangle59
set_option maxRecDepth 10000
set_option maxHeartbeats 500000
private theorem eqSum (l : List α) (f g : α → Nat) (h : ∀ x∈l,f x=g x) :
    total l f=total l g := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    change f a+total l f=g a+total l g
    rw [h a (by simp),ih (fun b hb => h b (by simp [hb]))]
private theorem addSum (l : List α) (f g : α → Nat) :
    total l (fun x => f x+g x) = total l f + total l g := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [total,List.map_cons,List.sum_cons] at ih ⊢;omega
private theorem timesSum (n : Nat) (l : List α) (f : α → Nat) :
    total l (fun x => n*f x) = n*total l f := by
  induction l with
  | nil => simp [total]
  | cons a l ih =>
    change n*f a + total l (fun x => n*f x) = n*(f a+total l f)
    rw [ih,Nat.mul_add]
private theorem zeroSum (l : List α) : total l (fun _ => 0) = 0 := by
  induction l with
  | nil => rfl
  | cons a l ih => simpa [total] using ih
private theorem swapSum (l : List α) (m : List β) (f : α → β → Nat) :
    total l (fun x => total m (f x)) = total m (fun y => total l (fun x => f x y)) := by
  induction m with
  | nil => exact zeroSum l
  | cons b m ih =>
    change total l (fun x => f x b + total m (f x)) = _ + _
    rw [addSum,ih]
    rfl
private theorem maxSum (l : List α) (f : α → Nat) (h : ∀ x, f x ≤ 6) :
    total l f ≤ 6*l.length := by
  induction l with
  | nil => simp [total]
  | cons a l ih =>
    have b:=h a
    simp only [total,List.map_cons,List.sum_cons,List.length_cons] at ih ⊢
    omega

theorem tripleSum (t : Tour) (v : V) :
    total (through v) (fun s => score t (takeSide s)) = 10*outdegree t v + 60 := by
  change total (through v) (fun s => total pairs (fun p => cut (takeSide s) p (t p)))=_
  rw [swapSum]
  calc
    _ = total pairs (fun p => 10*(tail p (t p)==v).toNat + 4*away v p) := by
      apply eqSum
      intro p hp
      exact edgeTerm v p.1 p.2 (t p) (Fin.ne_of_lt ((allPairs.2 p.1 p.2).mp hp))
    _ = _ := by rw [addSum,timesSum,timesSum,nonincident];rfl

private theorem outUpper (t : Tour) (h : ∀ x,score t x≤6) (v : V) : outdegree t v≤3 := by
  have lim:=maxSum (through v) (fun s => score t (takeSide s)) (fun s => h (takeSide s))
  rw [tripleSum,num] at lim
  omega
private theorem reversal (t : Tour) (x : V → Bool) :
    score (reverse t) x=score t (fun i => !(x i)) := by
  apply eqSum
  intro p _
  cases h:t p <;> cases hx:x p.1 <;> cases hy:x p.2 <;> simp [cut,reverse,h,head,tail,hx,hy]
private theorem incident : ∀ v : V,
    total pairs (fun p => (p.1 == v).toNat + (p.2 == v).toNat)=6 := by decide
private theorem complement (t : Tour) (v : V) : outdegree t v + outdegree (reverse t) v=6 := by
  unfold outdegree
  rw [←addSum]
  calc
    _ = total pairs (fun p => (p.1 == v).toNat + (p.2 == v).toNat) := by
      apply eqSum
      intro p _
      cases h:t p <;> simp [reverse,h,tail,Nat.add_comm]
    _ = 6 := incident v

/-- A labelled orientation of every pair has maximum directed cut at most six
    only if each vertex has exactly three outgoing arcs. -/
theorem regularOfCuts (t : Tour) (h : ∀ x,score t x≤6) (v : V) : outdegree t v=3 := by
  have a:=outUpper t h v
  have rh (x : V → Bool) : score (reverse t) x≤6 := by
    rw [reversal t x]
    exact h _
  have b:=outUpper (reverse t) rh v
  have c:=complement t v
  omega

/-- Connect the original mark score to the tournament score whenever the two
    bits on each marked pair are opposite. -/
theorem markScore (m : Marks) (op : ∀ p∈pairs,m p.2 p.1 = !(m p.1 p.2)) (x : V → Bool) :
    Triangle59.score m x = score (fun p => m p.1 p.2) x := by
  apply eqSum
  intro p hp
  simp only [hit,cut,op p hp]
  cases h:m p.1 p.2 <;> cases a:x p.1 <;> cases b:x p.2 <;> simp [tail,head,h,a,b]

#print axioms tripleSum
#print axioms regularOfCuts
#print axioms markScore
end Tournament59
