import Axis65
namespace Signed66
open Full62 Lift62 Parity63 Matching64 Axis65
set_option maxHeartbeats 9000000
set_option maxRecDepth 18000

def missPair (g : Graph) (x : Nat) (p : Pair) : Nat :=
  (decide (deg g x=6 ∧ on g x p.1=false ∧ on g x p.2=false)).toNat

private theorem degreeCap (v : Axis→Bool) (p : Pair) (hp : p∈pairs) : localDegree v p≤6 := by
  have z:=totalLe (axes.filter (fun i=>i != p.1 && i != p.2)) (fun i=>(v i).toNat)
    (fun _=>1) (fun i _=>Bool.toNat_le _)
  have fullSize (q : Pair) (hq : q∈pairs) : (axes.filter (fun i=>i != q.1 && i != q.2)).length=6 :=by
    decide +revert +kernel
  rw [const,fullSize p hp] at z
  exact z

theorem fullSplit (g : Graph) (b : Bool) (ds : Degrees g b) (p : Pair) (hp : p∈pairs)
    (a t : Bool) : faceTotal g b isFull p a t =
    marked g b p a t + total (cell (shore b) p a t) (fun x=>missPair g x p) := by
  unfold faceTotal marked
  rw [←add]
  apply totalCong
  intro x hx
  have d:=ds x (List.mem_filter.mp hx).1
  have cap:=degreeCap (on g x) p hp
  have decom:=lost (on g x) p hp
  change localDegree (on g x) p+_+_=deg g x at decom
  have ff:=full_iff_degree_eight g x
  cases hc:complete g x <;> cases h₁:on g x p.1 <;> cases h₂:on g x p.2 <;>
    simp_all [h,missPair,isFull] <;> first | omega | (split <;> simp_all <;> omega)

/-- A real signed six-face in Q8, its lost stars and the degree-six omissions it can host. -/
theorem physicalCapacity (g : Graph) (b : Bool) (six : SixBound g b) (ds : Degrees g b)
    (p : Pair) (hp : p∈pairs) (a t : Bool) :
    let s:=faceTotal g b c3 p a t
    let c:=faceTotal g b isFull p a t
    let k:=marked g b p a t
    let r:=debit g b p a t / 6
    debit g b p a t=6*r ∧ s+3*((k+1)/2)+3*r=158+c ∧
    total (cell (shore b) p a t) (fun x=>missPair g x p)≤k%2+2*r := by
  dsimp only
  let vs:=cell (shore b) p a t
  let degs:=fun x=>localDegree (on g x) p
  have lo : total vs (fun x=>low (degs x))=0 :=by
    have q:=totalCong vs (fun x=>low (degs x)) (fun _=>0) (by
      intro x hx
      have d:=ds x (List.mem_filter.mp hx).1
      have z:=lost (on g x) p hp
      change degs x+_+_=deg g x at z
      have h₁:=Bool.toNat_le (on g x p.1);have h₂:=Bool.toNat_le (on g x p.2)
      have n : ¬degs x≤2:=by omega
      simp [low,n])
    rw [const] at q;simpa using q
  have size (b : Bool) (p : Pair) (hp : p∈pairs) (a t : Bool) :
    (cell (shore b) p a t).length=32 :=by decide +revert +kernel
  have z:=six p hp a t
  change total vs (fun x=>4*c3 (degs x)+2*isFull (degs x))≤632+5*total vs (fun x=>low (degs x)) at z
  rw [add,scale,scale,lo] at z
  have point (d : Fin 7) : c3 d.val+low d.val=1+isFull d.val+3*extra d.val :=by decide +revert +kernel
  have congr:=totalCong vs (fun x=>c3 (degs x)+low (degs x))
    (fun x=>1+isFull (degs x)+3*extra (degs x)) (fun x _=>point ⟨_,Nat.lt_succ_of_le (degreeCap _ p hp)⟩)
  rw [add,add,add,scale,const,lo] at congr
  have len:vs.length=32:=size b p hp a t
  rw [len] at congr
  have splitC:=fullSplit g b ds p hp a t
  unfold debit odd faceTotal at *
  change total vs (fun x=>isFull (degs x))=marked g b p a t+total vs (fun x=>missPair g x p) at splitC
  change (316+2*total vs (fun x=>isFull (degs x))-(2*total vs (fun x=>c3 (degs x))+3*marked g b p a t+3*(marked g b p a t%2)))=_ ∧ _ ∧ _
  dsimp only [vs,degs] at *
  omega

#print axioms fullSplit
#print axioms physicalCapacity

/-- Cut on the two copies of the signed directions. The graph need not be bipartite. -/
theorem incidenceCut {α : Type} (tickets : List α) (first last : α→Nat)
    (S T : Nat→Bool) :
    total tickets (fun a=>(S (first a)).toNat) ≤
      total tickets (fun a=>(T (last a)).toNat) +
      total tickets (fun a=>((S (first a)) && !(T (last a))).toNat) := by
  rw [←add]
  apply totalLe
  intro a _
  cases S (first a) <;> cases T (last a) <;> decide

#print axioms incidenceCut
end Signed66

