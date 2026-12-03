import Weight77
namespace Peak77
open Core75 Fold75 Degree75 Sites75 Bound75 Field76 Sectors76 Merit77 Weight77
set_option maxRecDepth 5000
set_option maxHeartbeats 800000
def oddSide (E:Lab)(k:Axis)(s:Bool):=∀x∈shore k s,Odd E k x
theorem half (E:Lab)(k:Axis)(s b:Bool)(st:steady E)(o:oddSide E k s):
    total (part k s b) (squares E k)=1792:=by
  have point(x:Nat):total (H k) (fun a=>value E k (step x a) a)=squares E k x:=by
    have h(a:Axis):value E k (step x a) a=
        degH E k x*(E x a).toNat+lack E k x*(!E x a).toNat:=by
      simp only [value,st x a,twice]
      cases E x a <;>simp
    simp only [h,add,scale]
    rfl
  have q:=transfer k s b (value E k)
  have v:=totalCong (part k s (!b)) _ _ (fun x hx=>field E k x st (o x (List.mem_filter.mp hx).1))
  rw [v,const,Sectors76.length] at q
  simp only [point] at q
  exact q

theorem momentOdd (E:Lab)(st:steady E)(k:Axis)(s:Bool)(o:oddSide E k s):
    moment E k s=3584:=by
  unfold moment
  rw [←splitPart k s true,half _ _ _ _ st o,half _ _ _ _ st o]
theorem oddScore (E:Lab)(st:steady E)(k:Axis)(s:Bool)(o:oddSide E k s):
    6*Merit77.score E k s+7*shoreQ E k s+shoreQ (fold E k) k s=8192:=by
  have f:oddSide (fold E k) k s:=by
    intro x hx a ha b hb ne
    exact (parity E k a b (HM.mp ha) (HM.mp hb) x).trans (o x hx a ha b hb ne)
  have w:=weighted E st k s
  dsimp only at w
  rw [momentOdd E st k s o,momentOdd _ (stay E st k) k s f] at w
  omega
theorem peak (g:Graph)(sq:free g)(large:683≤edgeCount g)(k:Axis):
    ∃s,1366≤Merit77.score (on g) k s ∧ ¬oddSide (on g) k s:=by
  obtain ⟨s,h⟩:=necessary g sq large k
  refine ⟨s,h,?_⟩
  intro b
  have o:=oddScore _ (same g) k s b
  omega
#print axioms oddScore
#print axioms peak
end Peak77
