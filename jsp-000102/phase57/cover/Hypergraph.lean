import Generic
/-! Higher-arity bound for a support with any number of switches on each square. -/
namespace Cover57.Hyper
open Row353
open Cover57
set_option maxRecDepth 100000
set_option maxHeartbeats 5000000

def on (w g : Graph) (e : Nat) := w e && g e
def positive (w g : Graph) (f : Face) := odd (on w g) f &&
  (sides f).any (fun e => w e && !(g e))
def blank (w g : Graph) (f : Face) := odd w f && !((sides f).any (on w g))

private theorem fourXor : ∀a b c d : Bool,
    xor (xor (!a) (!b)) (xor (!c) (!d))=xor (xor a b) (xor c d) := by decide
private theorem potential_full (w g : Graph) (f : Face) (hc : full g f=false)
    (ho : odd (repair w g) f=true) :
    (full (enlarge w g) f).toNat ≤ (positive w g f).toNat := by
  cases h : full (enlarge w g) f
  · simp
  · have yes := List.all_eq_true.mp h
    have rel (e : Nat) (he : e∈sides f) : repair w g e = !(on w g e) := by
      have v:=yes e he
      cases hg:g e <;> cases hw:w e <;> simp_all [repair,on,enlarge]
    have a:=rel f.1 (by simp [sides])
    have b:=rel f.2.1 (by simp [sides])
    have c:=rel f.2.2.1 (by simp [sides])
    have d:=rel f.2.2.2 (by simp [sides])
    have pr : odd (on w g) f=true := by
      simpa only [odd,a,b,c,d,fourXor] using ho
    have miss : ∃e∈sides f, g e=false := by simpa [full] using hc
    obtain ⟨e,he,hg⟩ := miss
    have hw : w e=true := by simpa [enlarge,hg] using yes e he
    have nr : (sides f).any (fun e=>w e && !(g e))=true :=
      List.any_eq_true.mpr ⟨e,he,by simp [hw,hg]⟩
    simp [positive,pr,nr]

theorem potential_empty (w g : Graph) (hs : Syndrome w g) (f : Face) (hf : f∈faces)
    (h : empty g f=true) : blank w g f=true := by
  have mg (e : Nat) (h' : e∈sides f) : g e=false := by simpa using List.all_eq_true.mp h e h'
  have a:=mg f.1 (by simp [sides])
  have b:=mg f.2.1 (by simp [sides])
  have c:=mg f.2.2.1 (by simp [sides])
  have d:=mg f.2.2.2 (by simp [sides])
  have wr : odd w f=true := by simpa [odd,a,b,c,d] using (hs f hf).symm
  simp [blank,wr,sides,on,a,b,c,d]

private theorem size_union (w g : Graph) (l : List Nat) :
    total l (enlarge w g)=total l g+total (l.filter w) (fun e => !(g e)) := by
  induction l with
  | nil => simp [total]
  | cons a l ih =>
    cases h:g a <;> cases k:w a <;>
      simp [total,enlarge,List.filter,h,k] at * <;> omega

private theorem major (l : List Face) (f h : Face→Bool) (b : ∀x∈l,(f x).toNat≤(h x).toNat) :
    total l f≤total l h := by
  induction l with
  | nil => simp [total]
  | cons x l ih => exact Nat.add_le_add (b x (by simp)) (ih (fun y hy => b y (by simp [hy])))

private theorem wedgeAsPhysical (g : Graph) (h : ∀f∈faces,∃e∈sides f,g e=true) :
    3*edgeCount g≤2048+total faces (full g) := by
  have hn : ∀f∈Wedge56.faces,0<Wedge56.occupancy g f := by
    intro f hf
    have h' := h f hf
    rcases f with ⟨a,b,c,d⟩
    simp [sides] at h'
    cases ha:g a <;> cases hb:g b <;> cases hc:g c <;> cases hd:g d <;>
      simp_all [Wedge56.occupancy,Wedge56.boundary,Wedge56.total]
  have eq (q : Face) : (full g q).toNat=Wedge56.full g q := by
    rcases q with ⟨a,b,c,d⟩
    cases ha:g a <;> cases hb:g b <;> cases hc:g c <;> cases hd:g d <;>
      simp [full,sides,Wedge56.full,ha,hb,hc,hd]
  have z:=Wedge56.bound g hn
  change 3*edgeCount g≤2048+(faces.map (Wedge56.full g)).sum at z
  simpa only [total,funext eq] using z

/-- An arbitrary support may meet any physical square in 0,1,2,3 or 4 places. -/
theorem strict_capacity (w g : Graph) (hd : 683≤edgeCount g) (hc : SquareFree g) (hs : Syndrome w g) :
    3*total (supportOf w) (fun e=> !(g e)) < total faces (positive w g) := by
  have ho:=(source_odd_iff w g).mp hs
  have u:=wedgeAsPhysical (enlarge w g) (nonempty_union w g ho)
  have c:=major faces _ _ (fun f hf => potential_full w g f (hc f hf) (ho f hf))
  have e:=size_union w g physicalEdges
  change edgeCount (enlarge w g)=edgeCount g + total (supportOf w) (fun e=> !(g e)) at e
  omega

def RoleOK (w roles : Graph) :=
    3*total (supportOf w) (fun e=> !(roles e)) < total faces (positive w roles) →
    ∃ cover : List Nat, cover.length≤4 ∧ (∀ e∈cover,e∈physicalEdges) ∧
      ∀f∈faces, blank w roles f=true → ∃e∈cover,e∈sides f

def FiniteRoleTest (w : Graph) := ∀ roles : Graph, RoleOK w roles

/-- Only sublists of the physical support need to be priced. For distinct fifteen
    switches these are precisely the 32,768 inclusion vectors. -/
theorem from_sublists (word : List Nat)
    (cert : ∀ a : List Nat, a.Sublist word → RoleOK word.contains a.contains) :
    FiniteRoleTest word.contains := by
  intro g
  let a := word.filter g
  have ok := cert a (List.filter_sublist ..)
  have same (e : Nat) (h : word.contains e=true) : a.contains e=g e := by
    have he : e∈word := by simpa using h
    cases hh:g e <;> simp [a,List.contains_iff_mem,he,hh]
  have chosen : on word.contains a.contains=on word.contains g := by
    funext e
    cases h:word.contains e
    · simp only [on,h,Bool.false_and]
    · simp only [on,h,Bool.true_and,same e h]
  have unchosen : (fun e => word.contains e && !(a.contains e)) =
      (fun e => word.contains e && !(g e)) := by
    funext e
    cases h:word.contains e
    · simp only [h,Bool.false_and]
    · simp only [h,Bool.true_and,same e h]
  have count : total (supportOf word.contains) (fun e=> !(a.contains e)) =
      total (supportOf word.contains) (fun e=> !(g e)) := by
    unfold total
    apply congrArg List.sum
    apply List.map_congr_left
    intro e he
    change (!(a.contains e)).toNat=(!(g e)).toNat
    rw [same e (List.mem_filter.mp he).2]
  have pp : positive word.contains a.contains=positive word.contains g := by
    funext f; simp only [positive,chosen,unchosen]
  have bb : blank word.contains a.contains=blank word.contains g := by
    funext f; simp only [blank,chosen]
  simpa only [RoleOK,pp,bb,count] using ok

theorem arbitraryCover (w g : Graph) (test : FiniteRoleTest w) (hd : 683≤edgeCount g)
    (hc : SquareFree g) (hs : Syndrome w g) :
    ∃ c : List Nat,c.length≤4 ∧ (∀e∈c,e∈physicalEdges) ∧ HitsEmpties g c := by
  obtain ⟨c,small,valid,cov⟩ := test g (strict_capacity w g hd hc hs)
  exact ⟨c,small,valid,fun f hf he => cov f hf (potential_empty w g hs f hf he)⟩

#print axioms strict_capacity
#print axioms arbitraryCover
#print axioms from_sublists
end Cover57.Hyper

