import Distance78
namespace Pack78
open Shared78 Core75 Fold75 Degree75 Bound75
open Edge76 (Key slot)
set_option maxHeartbeats 1000000
def loss (g h:Graph)(e:Key):=(Edge76.value g e ^^ Edge76.value h e).toNat
abbrev Face:=Fin 256 × Axis × Axis
def indices (c:Face):List Key:=
  let (x,a,b):=c
  [slot x.val a,slot (step x.val b) a,slot x.val b,slot (step x.val a) b]
def evenAt (g:Graph)(c:Face):=even (shape (on g) c.2.1 c.2.2 c.1.val)
theorem eligible (c:Face)(e:Key)(v:e∈indices c):Edge76.valid e:=by
  obtain ⟨x,a,b⟩:=c
  simp only [indices,List.mem_cons,List.not_mem_nil,or_false]at v
  have h:x.val∈V:=List.mem_range.mpr x.isLt
  rcases v with v|v|v|v <;>subst e
  · exact Edge76.good _ _ h
  · exact Edge76.good _ _ (small _ b h)
  · exact Edge76.good _ _ h
  · exact Edge76.good _ _ (small _ a h)
theorem hit (g h:Graph)(c:Face)(v:evenAt g c≠evenAt h c):1≤total (indices c) (loss g h):=by
  have t:∀a b c d e f i j:Bool,even (a,b,c,d)≠even (e,f,i,j)→
     1≤(a^^e).toNat+((b^^f).toNat+((c^^i).toNat+((d^^j).toNat+0))):=by decide +kernel
  obtain ⟨x,a,b⟩:=c
  simp only [indices,total,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,loss,Edge76.get]
  exact t _ _ _ _ _ _ _ _ v
theorem within (l:List Key)(nd:l.Nodup)(h:∀e∈l,Edge76.valid e)(f:Key→Nat):
    total l f≤Edge76.sum f:=by
  let a:=fun x=>Edge76.single x (f x)
  have w:=totalCong l _ _ (fun x hx=> (Edge76.singles x (h x hx) (f x)).symm)
  change total l f=total l (fun x=>Edge76.sum (a x)) at w
  have p:total l (fun x=>Edge76.sum (a x))=Edge76.sum (fun e=>total l (fun x=>a x e)):=by
    unfold Edge76.sum; rw [swapTotals]
    apply totalCong;intro i _;rw [swapTotals]
  rw [w,p]
  apply Edge76.le; intro e _
  unfold a Edge76.single
  simp only [eq_comm (a:=e),pick l nd]
  split <;>omega
theorem packed (g h:Graph)(cs:List Face)(nd:(cs.flatMap indices).Nodup)
    (bad:∀c∈cs,evenAt g c≠evenAt h c):cs.length≤distance g h:=by
  have v:=within (cs.flatMap indices) nd (fun e he=>by
    obtain ⟨c,_,b⟩:=List.mem_flatMap.mp he;exact eligible c e b) (loss g h)
  have append(l k:List Nat):(l++k).sum=l.sum+k.sum:=by
    induction l with
    | nil=>simp
    | cons _ _ ih=>simp [ih,Nat.add_assoc]
  have t(l:List Face): total (l.flatMap indices) (loss g h)=total l (fun c=>total (indices c) (loss g h)):=by
    induction l with
    | nil=>rfl
    | cons x l ih=>simp only [total,List.flatMap_cons,List.map_append,append,List.sum_cons,List.map_cons] at *;rw [ih]
  have q:=totalLe cs _ _ (fun c hc=>hit g h c (bad c hc))
  rw [const,Nat.mul_one,←t]at q
  have e:Edge76.sum (loss g h)=distance g h:=distEq g h
  omega
def check (g:Graph)(cut:Nat)(cs:List Face):Bool:=
  decide (cs.flatMap indices).Nodup && cs.all (fun c=>decide
    (c.2.1≠c.2.2 ∧ c.2.1.val≠cut ∧ c.2.2.val≠cut ∧ evenAt g c=true))
theorem checked (g h:Graph)(cut:Nat)(cs:List Face)(ok:check g cut cs=true)
    (o:∀x∈V,∀a b:Axis,a≠b→a.val≠cut→b.val≠cut→even (shape (on h) a b x)=false):
    cs.length≤distance g h:=by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at ok
  apply packed g h cs ok.1
  intro c hc
  obtain ⟨ab,a,b,yes⟩:=ok.2 c hc
  have no:evenAt h c=false:=o _ (List.mem_range.mpr c.1.isLt) _ _ ab a b
  simp [yes,no]
#print axioms checked
end Pack78
