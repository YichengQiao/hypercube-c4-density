import Charge72

namespace Buckets73
open Charge72

/-- Each bucket is the list of even-depth sites of one or more disjoint trees. -/
inductive Picks : List (List Nat) → List Nat → Prop where
  | nil : Picks [] []
  | skip (b) : Picks bs xs → Picks (b::bs) xs
  | take : x ∈ b → Picks bs xs → Picks (b::bs) (x::xs)

/-- A matching of sufficient size can simultaneously leave all the chosen sites
unmatched. The alternating forest construction supplies this hypothesis. -/
def exposes (sites : List Nat) (edges : List (Nat×Nat)) (bs : List (List Nat)) (α : Nat) :=
  ∀ xs, Picks bs xs → ∃ (es : List (Nat×Nat)) (rest : List Nat),
    (∀ e∈es,e∈edges) ∧ (ends es ++ (xs++rest)).Perm sites ∧
    es.length+xs.length+rest.length≤α

def misses (v : Mask) (b : List Nat) := b.any (fun x=>!(v x))
def omitted (v : Mask) (bs : List (List Nat)) := (bs.filter (misses v)).length

private theorem witnesses (v : Mask) (bs : List (List Nat)) :
    ∃ xs, Picks bs xs ∧ xs.length=omitted v bs ∧ ∀ x∈xs,v x=false := by
  induction bs with
  | nil=>exact ⟨[],.nil,rfl,by simp⟩
  | cons b bs ih=>
    obtain ⟨xs,p,h,u⟩:=ih
    cases t : misses v b
    · exact ⟨xs,.skip b p,by simp [omitted,t,h],u⟩
    · obtain ⟨x,xm,xx⟩:=List.any_eq_true.mp t
      have absent : v x=false := by simpa using xx
      refine ⟨x::xs,.take xm p,by simp [omitted,t,h],?_⟩
      intro y hy
      rcases List.mem_cons.mp hy with eq|mem
      · rw [eq,absent]
      · exact u y mem

private theorem perm {l r : List Nat} (h : l.Perm r) (v : Mask) :
    weight l v=weight r v := by
  induction h with
  | nil=>rfl
  | cons a _ ih=>exact congrArg (fun n=>(v a).toNat+n) ih
  | swap x y l=>
    change (v y).toNat + ((v x).toNat + weight l v) =
      (v x).toNat + ((v y).toNat + weight l v)
    omega
  | trans _ _ a b=>exact a.trans b

private theorem plus (l r : List Nat) (v : Mask) :
    weight (l++r) v=weight l v+weight r v := by
  induction l with
  | nil=>simp [weight]
  | cons a l ih=>
    change (v a).toNat+weight (l++r) v=(v a).toNat+weight l v+weight r v
    omega

private theorem full (l : List Nat) (v : Mask) (yes : ∀ x∈l,v x=true) :
    weight l v=l.length := by
  induction l with
  | nil=>rfl
  | cons a l ih=>
    change (v a).toNat + weight l v=l.length+1
    rw [yes a (by simp),ih (by intro x hx;exact yes x (by simp [hx]))]
    simp [Nat.add_comm]

theorem bucketBound (sites : List Nat) (edges : List (Nat×Nat))
    (bs : List (List Nat)) (α : Nat) (v : Mask)
    (nd : sites.Nodup) (ok : independent edges v) (forest : exposes sites edges bs α) :
    weight sites v + omitted v bs ≤ α := by
  obtain ⟨xs,q,c,absent⟩:=witnesses v bs
  obtain ⟨es,rest,sub,p,ub⟩:=forest xs q
  let P : Partition sites := ⟨es,xs++rest,[],by simpa using p⟩
  have nd' := p.nodup_iff.mpr nd
  have excl (x : Nat) (hx : x∈ends es) : x∉xs := by
    intro hm
    exact (List.pairwise_append.mp nd').2.2 x hx x (by simp [hm]) rfl
  let m : Mask := fun x=>decide (x∈xs)
  have accepts : P.accepts v := ⟨fun e h=>ok e (sub e h), by simp [P]⟩
  have marks : P.marks v m := by
    intro x h t
    have hx : x∈ends es := by simpa [P] using h
    exact False.elim (excl x hx (of_decide_eq_true t))
  have bound:=charge sites P v m accepts marks
  have count:=full xs (lose v m) (by intro x hx;simp [lose,m,hx,absent x hx])
  have eq : weight sites (lose v m)=weight (ends es) (lose v m)+
      (weight xs (lose v m)+weight rest (lose v m)) := by
    rw [←perm p]
    rw [plus,plus]
  simp only [P,Partition.bound,List.length_append] at bound
  omega

theorem threshold37 (sites : List Nat) (edges : List (Nat×Nat))
    (bs : List (List Nat)) (α : Nat) (v : Mask)
    (nd : sites.Nodup) (ok : independent edges v) (forest : exposes sites edges bs α)
    (need : 37≤weight sites v) :
    omitted v bs≤α-37 ∧ (α=38 → omitted v bs≤1) ∧ (α=39 → omitted v bs≤2) := by
  have h:=bucketBound sites edges bs α v nd ok forest
  omega
#print axioms bucketBound
#print axioms threshold37


/-- Construction rules for locally checkable forests. Assemble disjoint blocks
in bucket order, merging multiple positive lists into a single bucket as needed.
The site permutation and final distinctness ensure disjointness. -/
inductive Forest (edges : List (Nat×Nat)) : List Nat → List (List Nat) → Nat → Prop where
  | residual (es : List (Nat×Nat)) (sub : ∀ e∈es,e∈edges)
      (cover : (ends es).Perm sites) : Forest edges sites [] es.length
  | tree (nonempty : ∃ x,x∈p)
      (allSites : ∀ x∈p, ∃ es : List (Nat×Nat),
        (∀ e∈es,e∈edges) ∧ (ends es ++ [x]).Perm sites ∧ es.length+1 ≤ n) :
      Forest edges sites [p] n
  | combine : Forest edges s a n → Forest edges t b m → (s++t).Perm sites →
      Forest edges sites (a++b) (n+m)
  | merge : Forest edges s (a::b::bs) n → Forest edges s ((a++b)::bs) n

private theorem treeExposes (edges : List (Nat×Nat)) (p sites : List Nat) (n : Nat)
    (nonempty : ∃ x,x∈p)
    (allSites : ∀ x∈p, ∃ es : List (Nat×Nat),
        (∀ e∈es,e∈edges) ∧ (ends es ++ [x]).Perm sites ∧ es.length+1 ≤ n) :
    exposes sites edges [p] n := by
  intro xs pick
  cases pick with
  | skip _ tail =>
    cases tail
    obtain ⟨x,h⟩:=nonempty
    obtain ⟨es,j,k,l⟩:=allSites x h
    exact ⟨es,[x],j,k,by simpa using l⟩
  | take mem tail =>
    cases tail
    obtain ⟨es,j,k,l⟩:=allSites _ mem
    exact ⟨es,[],j,k,by simpa using l⟩

private theorem mergeCount (v : Mask) (a b : List Nat) (bs : List (List Nat)) :
    omitted v ((a++b)::bs)≤omitted v (a::b::bs) := by
  have eq : misses v (a++b)=(misses v a || misses v b) := by simp [misses]
  cases u : misses v a <;> cases w : misses v b <;> simp [omitted,eq,u,w]

theorem localBound (sites : List Nat) (edges : List (Nat×Nat))
    (bs : List (List Nat)) (α : Nat) (v : Mask)
    (nd : sites.Nodup) (ok : independent edges v) (w : Forest edges sites bs α) :
    weight sites v + omitted v bs ≤ α := by
  induction w with
  | residual es sub cov =>
    apply bucketBound _ edges _ _ v nd ok
    intro xs pick
    cases pick
    exact ⟨es,[],sub,by simpa using cov,by simp⟩
  | tree ne allSites =>
    exact bucketBound _ edges _ _ v nd ok (treeExposes _ _ _ _ ne allSites)
  | combine lhs rhs hp il ir =>
    have nz:=List.pairwise_append.mp (hp.nodup_iff.mpr nd)
    have l:=il nz.1
    have r:=ir nz.2.1
    rw [←perm hp,plus]
    simp only [omitted,List.filter_append,List.length_append] at *
    omega
  | @merge s a b bs n w ih =>
    have l:=mergeCount v a b bs
    have r:=ih nd
    omega

theorem local37 (sites : List Nat) (edges : List (Nat×Nat))
    (bs : List (List Nat)) (α : Nat) (v : Mask)
    (nd : sites.Nodup) (ok : independent edges v) (w : Forest edges sites bs α)
    (need : 37≤weight sites v) :
    omitted v bs≤α-37 ∧ (α=38 → omitted v bs≤1) ∧ (α=39 → omitted v bs≤2) := by
  have h:=localBound sites edges bs α v nd ok w
  omega
#print axioms localBound
#print axioms local37
end Buckets73

