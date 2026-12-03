import Meet76
import Tight76

namespace Incident76
open Core75 Fold75 Degree75 Edge76 Charges76 Problem76 Repair75
set_option maxRecDepth 6000
set_option maxHeartbeats 1200000

private theorem different (x : Nat) {i j : Axis} (h : i ≠ j) :
    step x i ≠ step x j := fun eq => h (Sites75.inject x i j eq)

theorem star (p : Instance) (hx : x ∈ V) (touch : ∀ e, p.buy e → e=slot x e.1) :
    p.a = atV (on (extras p.g p.r)) x := by
  let H := extras p.g p.r
  change total axes (fun i => total (lower i) (fun t => w H (i,t))) =
    total axes (fun i => (on H x i).toNat)
  apply totalCong
  intro i _
  have hi : (slot x i).2 ∈ lower i := good x i hx
  have nd : (lower i).Nodup := List.nodup_range.filter _
  calc
    _ = total (lower i) (fun t => if t=(slot x i).2 then w H (i,t) else 0) := by
      apply totalCong
      intro t h
      by_cases q:t=(slot x i).2
      · rw [if_pos q]
      rw [if_neg q]
      cases z:value H (i,t)
      · simp [w,z]
      · exact (q (congrArg Prod.snd (touch (i,t) ⟨h,z⟩))).elim
    _ = (on H x i).toNat := by
      rw [pick _ nd, if_pos hi]
      change (value H (slot x i)).toNat=_
      rw [get]

private theorem blocks (p : Instance) (u : p.cut x i) (h : p.sharp x i) :
    ∀ e, p.buy e → Meet76.blocks p x i e := by
  intro e z
  obtain ⟨b,t,a⟩ := (p.pays u).2 h.2 e z
  exact ⟨b,t,a ▸ p.aimed x i b⟩

theorem impossible (p : Instance) (u : p.cut x i) (v : p.cut x j) (ne : i ≠ j) :
    False := by
  let l := Instance.triple x i j
  have unique : l.Nodup := by simp [l,Instance.triple,Sites75.stepNe,different x ne]
  have legal : ∀ t∈l, t∈V := by
    intro t ht
    simp only [l,Instance.triple,List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with a|a|a <;> subst t
    · exact u.1
    · exact small _ _ u.1
    · exact small _ _ u.1
  have count := bound p.E l unique legal
  have expansion : total l (q p.E) = q p.E x + q p.E (step x i) + q p.E (step x j) := by
    simp [l,Instance.triple,total,Nat.add_assoc]
  have center : 9 ≤ 2*atV p.E x+q p.E x := (num p.E x).2.1
  have min (t) : 5 ≤ atV p.E t+q p.E t := (num p.E t).1
  have a:=min (step x i)
  have b:=min (step x j)
  have extra:=Meet76.nils p u v ne
  have diff : slot x i ≠ slot x j := fun h => ne (congrArg Prod.fst h)
  obtain ⟨hp,si,sj⟩:=p.quota u v diff (by omega)
  have flow:=hp.2
  have qi:=p.sumDeg u
  have qj:=p.sumDeg v
  rw [si.1,si.2] at qi
  rw [sj.1,sj.2] at qj
  have budget : Q p.E ≤ total l (q p.E) := by omega
  have low : atV p.E x ≤ 4 := (num p.E x).2.2.2.1
    (show 2*atV p.E x+q p.E x=9 by omega)
  have away : step x p.k ∉ l := by
    simp [l, Instance.triple, Ne.symm (Sites75.stepNe x p.k),
      different x (Ne.symm u.2.1), different x (Ne.symm v.2.1)]
  have high := (clean p.E l unique legal budget (step x p.k) (small x p.k u.1) away).2
  have allBuy := Meet76.incident p u v ne (blocks p u si) (blocks p v sj)
  have many := star p u.1 allBuy
  have lim := p.limit
  have pos : 0<p.a := by omega
  have up : p.E x p.k = true := by
    obtain ⟨t,loc,d,_,yes,no⟩:=Sites75.source p.r p.g p.k
      (fun z h => (p.keep z h).symm) pos
    have paid : p.buy (slot t d) := by
      refine ⟨good t d loc,?_⟩
      simp [get,Budget76.extra,yes,no]
    have ok:=p.paidTT hp _ paid
    rw [allBuy _ paid,Budget76.tt] at ok
    exact (Bool.and_eq_true_iff.mp ok).1
  have f:=p.losses hp x u.1 up
  change p.a=atV p.R x at many
  have left : 5 ≤ atV p.F x + q p.F x := (num p.F x).1
  have right : 5 ≤ atV p.F (step x p.k)+q p.F (step x p.k) := (num p.F (step x p.k)).1
  have both : q p.F x+q p.F (step x p.k) ≤ Q p.F :=
    Sites75.pair V List.nodup_range x (step x p.k) u.1 (small _ _ u.1)
      (Sites75.stepNe x p.k) (q p.F)
  omega

#print axioms impossible
end Incident76
