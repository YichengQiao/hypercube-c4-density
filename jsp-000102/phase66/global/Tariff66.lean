import Std
namespace Tariff66
/-- Contraindicating rational multipliers are scaled to signed integers. -/
def sum (xs : List α) (f : α→Int) : Int :=
  (xs.map f).sum
theorem sum_add (xs : List α) (a b : α→Int) :
    sum xs (fun x=>a x+b x)=sum xs a+sum xs b :=by
  induction xs with
  | nil=>simp [sum]
  | cons h t ih=>simp only [sum,List.map_cons,List.sum_cons] at ih ⊢;omega
theorem sum_mul (xs : List α) (w : Int) (a : α→Int) :
    sum xs (fun x=>w*a x)=w*sum xs a :=by
  induction xs with
  | nil=>simp [sum]
  | cons h t ih=>simp only [sum,List.map_cons,List.sum_cons,Int.mul_add] at ih ⊢;omega
theorem sum_le (xs : List α) (a b : α→Int) (h : ∀ x∈xs,a x≤b x) : sum xs a≤sum xs b :=by
  induction xs with
  | nil=>simp [sum]
  | cons v t ih=>
    have hv:=h v (by simp)
    have ht:=ih (fun x hx=>h x (by simp [hx]))
    simp only [sum,List.map_cons,List.sum_cons] at ht ⊢;omega
theorem swap (xs : List α) (ys : List β) (f : α→β→Int) :
    sum xs (fun x=>sum ys (f x))=sum ys (fun y=>sum xs (fun x=>f x y)) :=by
  induction xs with
  | nil=>
    induction ys with
    | nil=>rfl
    | cons h t ih=>simp only [sum,List.map_nil,List.sum_nil,List.map_cons,List.sum_cons] at ih ⊢;omega
  | cons h t ih=>
    change sum ys (f h)+sum t (fun x=>sum ys (f x)) =
      sum ys (fun y=> f h y + sum t (fun x=>f x y))
    rw [sum_add,ih]

/-- For a physical assignment on sites, row equalities and signed upper bounds can only
contribute a total score at least the required tariff. Tables need bound each site's
score on its allowed masks. A strict gap between the totals rules out the assignment. -/
theorem excludes (sites : List α) (rows : List β) (mask : α→γ) (domain : α→γ→Prop)
    (weight price : β→Int) (value : α→γ→β→Int) (siteMax : α→Int)
    (physical : ∀x∈sites, domain x (mask x))
    (validRow : ∀r∈rows,
      (sum sites (fun x=>value x (mask x) r)=price r) ∨
      (weight r≤0 ∧ sum sites (fun x=>value x (mask x) r)≤price r))
    (table : ∀x∈sites, ∀s, domain x s→sum rows (fun r=>weight r*value x s r)≤siteMax x)
    (gap : sum sites siteMax < sum rows (fun r=>weight r*price r)) : False :=by
  have upper:=sum_le sites _ siteMax (fun x hx=>table x hx _ (physical x hx))
  have lower:=sum_le rows (fun r=>weight r*price r)
    (fun r=>sum sites (fun x=>weight r*value x (mask x) r)) (by
      intro r hr
      change weight r * price r ≤ sum sites (fun x=>weight r * value x (mask x) r)
      rw [sum_mul sites (weight r) (fun x=>value x (mask x) r)]
      rcases validRow r hr with eq | ⟨hw,hu⟩
      · simp [eq]
      · exact Int.mul_le_mul_of_nonpos_left hw hu)
  rw [←swap sites rows (fun x r=>weight r * value x (mask x) r)] at lower
  omega
#print axioms excludes
end Tariff66

