import Shift74
namespace LeanParity74
open QuarterCuts69 Full62 Physical66 Move74 Shift74
open Transfer63 (tot)
set_option maxHeartbeats 1200000

def group (d : Axis) (s : Bool) := (lows d).filter (fun u=>parity u==s)
def size (g : Graph) (d : Axis) (s : Bool) :=
  tot (group d s) (fun u=>(on g u d).toNat)
def score (g : Graph) (p : Axis→Bool) := tot axes (fun d=>size g d (!(p d)))

private theorem card (d : Axis) (s : Bool) :
    (group d s).length=64 := by native_decide +revert
private theorem toggle (x : Fin 256) (i : Axis) :
    parity (step x.val i)= !(parity x.val) := by native_decide +revert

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

private theorem diff (d : Axis) (s : Bool) (x y : Nat)
    (a : x∈group d s) (b : y∈group d (!s)) : addr x d≠addr y d := by
  obtain ⟨hx,pa⟩:=List.mem_filter.mp a
  obtain ⟨hy,pb⟩:=List.mem_filter.mp b
  rw [front x d hx,front y d hy]
  intro e
  have v:x=y:=by omega
  subst y
  cases s <;> simp_all

/-- Missing edges of favored parity cannot be added even within any
    of their seven incident facets. -/
def preferred (g : Graph) (p : Axis→Bool) :=
   ∀ i d, i≠d → ∀ s x, parity x=p d → ¬qualifies g i d s x

theorem shift (g : Graph) (sq : free g) (p : Axis→Bool) (i d : Axis) (ne : i≠d)
    (s : Bool) (x : Nat) (px : parity x=p d) (good : qualifies g i d s x)
    (large : 65≤direction g d) :
    ∃ b : Graph, free b ∧ (∀ a, direction b a=direction g a) ∧ score b p+1=score g p := by
  have hx:=good.1
  have lo:=good.2.1
  have absent:=good.2.2.2.1
  have inside : x∈group d (p d):=by simp [group,lows,hx,lo,px]
  have back : step x i∈group d (!(p d)):=by
    obtain ⟨small,_,keep⟩:=facts ⟨x,hx⟩ i d ne
    have par:=toggle ⟨x,hx⟩ i
    simp [group,lows,small,par,px,keep,lo]
  obtain ⟨y,hy,pick,cut⟩ : ∃ y∈group d (!(p d)), on g y d=true ∧
      on (swap g d x y) (step x i) d=false:=by
    cases eq:on g (step x i) d
    · have num:=split g d (p d)
      have m:=(present g d (group d (p d))).1
      rw [card] at m
      change size g d (p d)≤64 at m
      have positive : 0<size g d (!(p d)) := by omega
      obtain ⟨y,a,u⟩:=(present g d (group d (!(p d)))).2 positive
      refine ⟨y,a,u,?_⟩
      have dis:=Ne.symm (diff d _ x (step x i) inside back)
      unfold on at eq
      simp [swap,write,on,dis,eq]
    · exact ⟨step x i,back,eq,by simp [swap,on,write]⟩
  let b:=swap g d x y
  have xl:=(List.mem_filter.mp inside).1
  have yl:=(List.mem_filter.mp hy).1
  have dis:=diff d _ x y inside hy
  have point:on b x d=true:=by simp [b,swap,on,write,dis]
  have loss:on b y d=false:=by simp [b,swap,on,write]
  have stay (z : Nat) (m : z∈lows d) (a : z≠x) (c : z≠y) :
      on b z d=on g z d:=by
    have u:=front z d m
    have v:=front x d xl
    have w:=front y d yl
    have f:addr z d≠addr x d:=by omega
    have e:addr z d≠addr y d:=by omega
    simp [b,swap,on,write,f,e]
  have nd (t : Bool) : (group d t).Nodup := (List.nodup_range.filter _).filter _
  have plus : size b d (p d)=size g d (p d)+1:=by
    apply increment (group d _) (nd _) x inside
    · simp [point,absent]
    · intro z m c
      have f:=diff d _ z y m hy
      exact congrArg Bool.toNat (stay z (List.mem_filter.mp m).1 c (fun t=>f (by rw [t])))
  have minus : size g d (!(p d))=size b d (!(p d))+1:=by
    apply increment (group d _) (nd _) y hy
    · simp [loss,pick]
    · intro z m c
      have f:=diff d _ x z inside m
      exact congrArg Bool.toNat (stay z (List.mem_filter.mp m).1 (fun t=>f (by rw [t])) c).symm
  have same (a : Axis) (n : a≠d) (t : Bool) : size b a t=size g a t := by
    apply congrArg List.sum
    apply List.map_congr_left
    intro z _
    simp only [b,swap,Move74.off _ _ _ _ _ _ n]
  refine ⟨b,preserves g sq i d ne s x y good cut,?_,?_⟩
  · intro a
    have u:=split g a (p a)
    have v:=split b a (p a)
    by_cases eq:a=d
    · subst a;omega
    · have e:=same a eq (p a)
      have f:=same a eq (!(p a))
      omega
  · have na : axes.Nodup := by decide +kernel
    have mem : ∀ k : Axis,k∈axes:=by decide +kernel
    exact (increment axes na d (mem d) (fun k=>size b k (!(p k)))
       (fun k=>size g k (!(p k))) minus (fun k _ l=>(same k l _).symm)).symm

theorem representative (g : Graph) (sq : free g) (large : ∀ d,65≤direction g d)
    (p : Axis→Bool) :
    ∃ b : Graph, free b ∧ (∀ d,direction b d=direction g d) ∧ preferred b p := by
  classical
  have go (n : Nat) : ∀ a : Graph, free a → (∀ d,direction a d=direction g d) →
      score a p=n → ∃ b : Graph,free b ∧ (∀ d,direction b d=direction g d) ∧ preferred b p :=by
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro a ha counts val
      by_cases ok:preferred a p
      · exact ⟨a,ha,counts,ok⟩
      · have v : ∃ i d s x,i≠d ∧ parity x=p d ∧ qualifies a i d s x :=by
          apply Classical.byContradiction
          intro no
          exact ok (fun i d ne s x pa hit=>no ⟨i,d,s,x,ne,pa,hit⟩)
        obtain ⟨i,d,s,x,ne,pa,hit⟩:=v
        obtain ⟨b,bb,ds,sc⟩:=shift a ha p i d ne s x pa hit (by rw [counts]; exact large d)
        exact ih (score b p) (by omega) b bb (fun k=>(ds k).trans (counts k)) rfl
  exact go (score g p) g sq (fun _=>rfl) rfl
#print axioms representative
end LeanParity74
