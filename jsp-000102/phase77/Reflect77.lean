import Merit77
namespace Reflect77
open Core75 Fold75 Degree75 Sites75 Sectors76 Merit77
set_option maxRecDepth 4000
set_option maxHeartbeats 800000
def flip (g:Graph)(a:Axis) :Graph:=fun e=>on g (step (e/8) a) ⟨e%8,by omega⟩
theorem acted (g:Graph)(a i:Axis)(x:Nat):
    on (flip g a) x i=on g (step x a) i:=by
  have d:addr x i / 8=min x (step x i):=by unfold addr;have:=i.isLt;omega
  have h:(⟨addr x i%8,by omega⟩:Axis)=i:=by apply Fin.ext;dsimp [addr];have:=i.isLt;omega
  change on g (step (addr x i / 8) a) ⟨addr x i%8,by omega⟩=_
  rw [h,d]
  by_cases m:x≤step x i
  · rw [Nat.min_eq_left m]
  rw [Nat.min_eq_right (by omega),commute x i a,same]
theorem legal (g:Graph)(a:Axis)(f:free g):free (flip g a):=by
  intro x hx i j ne
  simp only [acted,commute x i a,commute x j a]
  exact f _ (List.mem_range.mp (small x a (List.mem_range.mpr hx))) i j ne

def lower (d:Axis):=V.filter fun x=> !x.testBit d.val
def column (g:Graph)(i:Axis):=total (lower i) (fun x=>(on g x i).toNat)
theorem count (g:Graph)(a i:Axis):column (flip g a) i=column g i:=by
  unfold column
  simp only [acted]
  by_cases h:a=i
  · subst a;simp only [same]
  unfold lower
  rw [filtered,filtered,←repeatSum (fun x=>if !x.testBit i.val then (on g x i).toNat else 0) a]
  simp only [Sectors76.side _ a i h]
theorem size (g:Graph)(a:Axis):edgeCount (flip g a)=edgeCount g:=by
  change total axes (column (flip g a))=total axes (column g)
  exact totalCong _ _ _ (fun i _=>count _ _ i)
def route (a k:Axis)(s:Bool):=if a=k then !s else s
theorem convert (a k:Axis)(s:Bool)(f:Nat→Nat):
    total (shore k s) (fun x=>f (step x a))=total (shore k (route a k s)) f:=by
  by_cases h:a=k
  · subst a;simp only [route,↓reduceIte];exact exchange _ _ _
  unfold shore
  simp only [route,if_neg h]
  rw [filtered,filtered,←repeatSum (fun x=>if x.testBit k.val==s then f x else 0) a]
  simp only [Sectors76.side _ a k h]
theorem mirrored (g:Graph)(a k:Axis)(s:Bool):
    Merit77.score (on (flip g a)) k s=Merit77.score (on g) k (route a k s):=by
  have t:=Merit77.both (on (flip g a)) (same _) k s
  have u:=Merit77.both (on g) (same _) k (route a k s)
  have m:joins (on (flip g a)) k s=joins (on g) k (route a k s):=by
    unfold joins
    rw [←convert a k s]
    simp only [acted]
  have n:total (shore k s) (row (on (flip g a)) k)=total (shore k (route a k s)) (row (on g) k):=by
    rw [←convert a k s]
    apply totalCong;intro x _
    unfold row
    apply totalCong;intro i _
    rw [acted,acted,acted,commute x i a]
  omega

inductive Trans (g:Graph):Graph→Prop
  | base : Trans g g
  | more {h}: Trans g h → (a:Axis) → Trans g (flip h a)
def high (g:Graph)(i:Axis):=1366≤Merit77.score (on g) i false

theorem sequence (g:Graph)(sq:free g)(big:683≤edgeCount g)(l:List Axis):
    ∃ h, Trans g h ∧ free h ∧ edgeCount h=edgeCount g ∧ (∀i,column h i=column g i) ∧
     (∀i∈l,high h i):=by
  induction l with
  | nil=>exact ⟨g,.base,sq,rfl,fun _=>rfl,by simp⟩
  | cons a l ih=>
    obtain ⟨h,path,f,eq,all,done⟩:=ih
    by_cases t:high h a
    · refine ⟨h,path,f,eq,all,?_⟩
      intro i m
      rcases List.mem_cons.mp m with e|e
      · subst i;exact t
      exact done i e
    have other:1366≤Merit77.score (on h) a true:=by
      have e:=cover h f a
      unfold high at t
      omega
    refine ⟨_,path.more a,legal h a f,(size h a).trans eq,fun i=>(count h a i).trans (all i),?_⟩
    intro i m
    unfold high
    rw [mirrored]
    by_cases b:a=i
    · subst i;simpa [route] using other
    rw [route,if_neg b]
    exact done i ((List.mem_cons.mp m).resolve_left (Ne.symm b))
theorem normalize (g:Graph)(sq:free g)(large:683≤edgeCount g):
    ∃ h,Trans g h ∧ free h ∧ edgeCount h=edgeCount g ∧
     (∀i,column h i=column g i) ∧ (∀ i,high h i):=by
  obtain ⟨h,p,q,e,m,b⟩:=sequence g sq large axes
  exact ⟨h,p,q,e,m,fun i=>b i (member i)⟩
#print axioms normalize
end Reflect77
