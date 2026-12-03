import Move74
namespace Shift74
open Full62 QuarterCuts69 Light71 Physical66 Boundary69 Move74
open Transfer63 (tot)
set_option maxHeartbeats 1400000
set_option maxRecDepth 12000

theorem increment [DecidableEq α] (v : List α) (nd : v.Nodup) (x : α)
    (mem : x∈v) (f g : α→Nat) (point : g x=f x+1)
    (off : ∀ y∈v,y≠x → g y=f y) : tot v g=tot v f+1 := by
  induction v with
  | nil => simp at mem
  | cons y l ih =>
    have z:=List.nodup_cons.mp nd
    change g y+tot l g=f y+tot l f+1
    by_cases eq:y=x
    · subst y
      have u:tot l g=tot l f := by
        apply congrArg List.sum
        apply List.map_congr_left
        intro k hk
        exact off k (.tail _ hk) (fun e =>z.1 (e ▸ hk))
      omega
    · have u:=off y (.head _) eq
      have t:=ih z.2 ((List.mem_cons.mp mem).resolve_left (Ne.symm eq))
        (fun k hk=>off k (.tail _ hk))
      omega

private theorem low (x : Fin 256) (d : Axis) (h : x.val.testBit d.val=false) :
    addr x.val d=8*x.val+d.val := by native_decide +revert

theorem front (x : Nat) (d : Axis) (hx : x∈lows d) :
    addr x d=8*x+d.val := by
  have h:=List.mem_filter.mp hx
  have a:=List.mem_range.mp h.1
  exact low ⟨x,a⟩ d (by simpa using h.2)

def face (i d : Axis) (s : Bool) := half (lows d) i s

private theorem length (i d : Axis) (ne : i≠d) (s : Bool) :
    (face i d s).length=64 := by native_decide +revert

private theorem splitList (v : List Nat) (i : Axis) (s : Bool) (f : Nat→Nat) :
    tot (half v i s) f + tot (half v i (!s)) f = tot v f := by
  induction v with
  | nil => rfl
  | cons x xs ih =>
    cases s <;> cases q : x.testBit i.val <;>
      simp [tot, half, List.filter_cons, q] at * <;> omega

theorem split (g : Graph) (i d : Axis) (s : Bool) :
    joins g i d s + joins g i d (!s)=direction g d :=
  splitList (lows d) i s (fun x=>(on g x d).toNat)

theorem present (g : Graph) (d : Axis) (l : List Nat) :
    tot l (fun x=>(on g x d).toNat)≤l.length ∧
    (0<tot l (fun x=>(on g x d).toNat) → ∃ x∈l,on g x d=true) := by
  induction l with
  | nil=>simp [tot]
  | cons z l ih =>
    cases h:on g z d
    · simp only [tot,List.map_cons,List.sum_cons,List.length_cons,h,Bool.toNat_false,
        Nat.zero_add] at *
      exact ⟨by omega,fun p=>by obtain ⟨x,a,b⟩:=ih.2 p; exact ⟨x,.tail _ a,b⟩⟩
    · refine ⟨?_,fun _=>⟨z,.head _,h⟩⟩
      simp only [tot,List.map_cons,List.sum_cons,List.length_cons,h,Bool.toNat_true] at *
      omega

theorem spare (g : Graph) (i d : Axis) (s : Bool) (ne : i≠d)
    (large : 65≤direction g d) : ∃ y∈face i d (!s), on g y d=true := by
  have a:= (present g d (face i d s)).1
  rw [length i d ne s] at a
  change joins g i d s≤64 at a
  have e:=split g i d s
  have : 0<joins g i d (!s):=by omega
  exact (present g d (face i d (!s))).2 this

private theorem distinct (i d : Axis) (s : Bool) (x y : Nat)
    (hx : x∈face i d s) (hy : y∈face i d (!s)) : addr x d≠addr y d := by
  have a:=List.mem_filter.mp hx
  have b:=List.mem_filter.mp hy
  rw [front _ _ a.1,front _ _ b.1]
  intro eq
  have p:x=y:=by omega
  subst y
  have e:=a.2;have f:=b.2
  cases s <;> simp_all

theorem transfer (g : Graph) (sq : free g) (i d : Axis) (ne : i≠d) (s : Bool)
    (x : Nat) (good : qualifies g i d s x) (large : 65≤direction g d) :
    ∃ b : Graph, free b ∧ (∀ a, direction b a=direction g a) ∧
      joins b i d s=joins g i d s+1 ∧
      (∀ a, a≠d → joins b i a s=joins g i a s) := by
  obtain ⟨hx,lo,si,absent,_⟩:=good
  have inside : x∈face i d s:=by simp [face,half,lows,hx,lo,si]
  have back : step x i∈face i d (!s):=by
    obtain ⟨small,sg,keep⟩:=facts ⟨x,hx⟩ i d ne
    simp [face,half,lows,small,sg,si,keep,lo]
  obtain ⟨y,hy,pick,cut⟩ : ∃ y∈face i d (!s), on g y d=true ∧
      on (swap g d x y) (step x i) d=false:=by
    cases eq:on g (step x i) d
    · obtain ⟨y,m,n⟩:=spare g i d s ne large
      refine ⟨y,m,n,?_⟩
      have diff:=Ne.symm (distinct i d s x (step x i) inside back)
      unfold on at eq
      simp [swap,write,on,diff,eq]
    · exact ⟨step x i,back,eq,by simp [swap,on,write]⟩
  let b:=swap g d x y
  have xl:=(List.mem_filter.mp inside).1
  have yl:=(List.mem_filter.mp hy).1
  have diff:=distinct i d s x y inside hy
  have point:on b x d=true:=by simp [b,swap,on,write,diff]
  have loss:on b y d=false:=by simp [b,swap,on,write]
  have stay (z : Nat) (m : z∈lows d) (a : z≠x) (c : z≠y) :
      on b z d=on g z d:=by
    have u:=front z d m
    have v:=front x d xl
    have w:=front y d yl
    have f:addr z d≠addr x d:=by omega
    have e:addr z d≠addr y d:=by omega
    simp [b,swap,on,write,f,e]
  have nd (t : Bool) : (face i d t).Nodup := (List.nodup_range.filter _).filter _
  have plus : joins b i d s=joins g i d s+1:=by
    apply increment (face i d s) (nd s) x inside
    · simp [point,absent]
    · intro z m c
      have f:=distinct i d s z y m hy
      exact congrArg Bool.toNat (stay z (List.mem_filter.mp m).1 c (fun t=>f (by rw [t])))
  have minus : joins g i d (!s)=joins b i d (!s)+1:=by
    apply increment (face i d (!s)) (nd (!s)) y hy
    · simp [loss,pick]
    · intro z m c
      have f:=distinct i d s x z inside m
      exact congrArg Bool.toNat (stay z (List.mem_filter.mp m).1 (fun t=>f (by rw [t])) c).symm
  have same (a : Axis) (n : a≠d) (t : Bool) : joins b i a t=joins g i a t := by
    apply congrArg List.sum
    apply List.map_congr_left
    intro z _
    simp only [b,swap,Move74.off _ _ _ _ _ _ n]
  refine ⟨b,preserves g sq i d ne s x y ⟨hx,lo,si,absent,by assumption⟩ cut,?_,plus,fun a n=>same a n s⟩
  intro a
  have u:=split g i a s
  have v:=split b i a s
  by_cases eq:a=d
  · subst a;omega
  · have e:=same a eq s
    have f:=same a eq (!s)
    omega

#print axioms transfer
end Shift74
