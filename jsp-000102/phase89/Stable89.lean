import Trim89
import Tiers88
namespace Stable89
open Core75 Repair75 Shared78 Degree75 Defect80 Ledger80
set_option maxHeartbeats 1300000
def prior (H:Graph):=∀g,free g→edgeCount g=683→15≤distance g H
def hits (H g S R:Graph):= (∀x,S x=true→(extras g H) x=true) ∧
  (∀x,R x=true→(extras H g) x=true)
def restored (g S R:Graph)(x:Nat):= (g x || S x) && !R x
theorem restore (H g S R:Graph)(sz:edgeCount H=682)(gg:edgeCount g=683)
    (d:delta g H=7)(p:prior H)(h:hits H g S R)(pos:0<edgeCount S)
    (f:free (restored g S R)):
    edgeCount S<edgeCount R:=by
  let J:=restored g S R
  have a (x:Nat):(J x).toNat+(R x).toNat=(g x).toNat+(S x).toNat ∧
      ((extras J H) x).toNat+(S x).toNat=((extras g H) x).toNat:=by
    have l:=h.1 x
    have t:=h.2 x
    unfold extras J restored at *
    cases u:H x <;> cases v:g x <;> cases w:S x <;> cases z:R x <;> simp_all
  have b:=Edge76.eq (fun x=>Edge76.w J x+Edge76.w R x)
      (fun x=>Edge76.w g x+Edge76.w S x) (fun x _=>(a (Trim89.code x)).1)
  have t:=Edge76.eq (fun x=>Edge76.w (extras J H) x+Edge76.w S x)
      (Edge76.w (extras g H)) (fun x _=>(a (Trim89.code x)).2)
  simp only [Edge76.plus,Edge76.mass]at b t
  change delta J H+edgeCount S=delta g H at t
  by_cases v:edgeCount J<683
  · omega
  obtain ⟨K,o,n,l⟩:=Trim89.trim H 683 (by omega) (edgeCount J-683) J f (by omega)
  have u:=p K o n
  have w:=difference K H
  unfold distance at u
  omega

/-- Input of the inverse enumeration, restricted to the three defect tiers. -/
def test (H:Graph):=∀g,free g→edgeCount g=683→delta g H=7→delta H g=8→
    (scaled g=456 ∨ scaled g=472 ∨ scaled g=488)→False
def floor:=∀g,free g→edgeCount g=683→456≤scaled g

theorem exact (g H:Graph)(o:allOdd H)(sz:edgeCount H=682)(p:prior H)
    (base:floor)(cert:test H)(f:free g)(n:edgeCount g=683):8≤delta g H:=by
  have t:=p g f n
  have m:=difference g H
  unfold distance at t
  by_cases r:delta g H=7
  · let W:=xorWord g H
    have b:xorWord g W=H:=by
      funext x
      unfold W xorWord
      cases g x <;>cases H x <;>rfl
    have rW:Slack86.M g W=extras g H:=by
      funext x
      unfold Slack86.M extras W xorWord
      cases g x<;>cases H x<;>rfl
    have costW:=Ledger80.cost g W
    rw [b] at costW
    unfold distance at costW
    have h:=Slack86.budget g W f ((parity g W).mp (by rw [b];exact o)) n
    rw [rW]at h
    have v:edgeCount (extras g H)=7:=r
    have l:=base g f n
    obtain ⟨k,u,a,_⟩:=Parity81.physical g
    exact False.elim (cert g f n r (by omega) (by omega))
  omega

theorem bound (H:Graph)(o:allOdd H)(sz:edgeCount H=682)(p:prior H)
    (base:floor)(cert:test H)(g:Graph)(f:free g)(n:683≤edgeCount g):
    8≤delta g H ∧ 9≤delta H g ∧ 17≤distance g H:=by
  obtain ⟨K,w,y,z⟩:=Trim89.trim H 683 (by omega) (edgeCount g-683) g f (by omega)
  have x:=exact K H o sz p base cert w y
  have m:=difference g H
  unfold distance
  omega

#print axioms restore
#print axioms bound
end Stable89
