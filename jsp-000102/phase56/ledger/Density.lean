import Bridge
import Wedge

namespace Row353
set_option maxRecDepth 100000
set_option maxHeartbeats 5000000

private theorem full_eq (g : Graph) (q : Face) : (full g q).toNat = Wedge56.full g q := by
  rcases q with ⟨a,b,c,d⟩
  cases ha : g a <;> cases hb : g b <;> cases hc : g c <;> cases hd : g d <;>
    simp [full,sides,Wedge56.full,ha,hb,hc,hd]

private theorem wedged (g : Graph) (h : ∀ f∈faces, ∃e∈sides f,g e=true) :
    3*edgeCount g ≤ 2048+total faces (full g) := by
  have hn : ∀ f∈Wedge56.faces,0<Wedge56.occupancy g f := by
    intro q hq
    have hit := h q hq
    rcases q with ⟨a,b,c,d⟩
    simp [sides] at hit
    cases ha : g a <;> cases hb : g b <;> cases hc : g c <;> cases hd : g d <;>
      simp_all [Wedge56.occupancy,Wedge56.boundary,Wedge56.total]
  have w := Wedge56.bound g hn
  have eq : (fun f => (full g f).toNat)=Wedge56.full g := funext (full_eq g)
  change 3*edgeCount g≤2048+(faces.map (Wedge56.full g)).sum at w
  simpa only [total,eq] using w

/-- A genuine Q8 graph with this physical square syndrome, at least 683 edges
    and no full face admits an explicit four-edge cover of its empty faces. -/
theorem smallCover (g : Graph) (hg : 683≤edgeCount g) (hc : SquareFree g) (hs : hasSyndrome g) :
    (privateDeaths g).length≤4 ∧ HitsEmpties g (privateDeaths g) := by
  have ho := (source_odd_iff g).mp hs
  obtain hh | hh := physicalDichotomy g hc ho
  · have w := wedged (unionGraph g) (nonempty_union g ho)
    rw [union_count] at w
    omega
  · exact hh

def NoSmallEmptyCover : Prop := ∀ g : Graph, 683≤edgeCount g → SquareFree g →
  ∀ c : List Nat, (∀e∈c,e∈physicalEdges) → c.length≤4 → ¬HitsEmpties g c

private theorem private_valid : privateEdges.all physicalEdges.contains=true := by decide +kernel

theorem chart_exclusion (h4 : NoSmallEmptyCover) (g : Graph) (hg : 683≤edgeCount g)
    (hc : SquareFree g) {m : Nat → Nat} (hm : PhysicalRelabel m) :
    ¬hasSyndrome (pull m g) := by
  intro hs
  let h := pull m g
  have high : 683≤edgeCount h := (relabel_count g m hm).symm ▸ hg
  have free := relabel_clean g m hm hc
  have cover := smallCover h high free hs
  have hv : ∀e∈privateDeaths h,e∈physicalEdges := by
    intro e he
    have hp := (List.mem_filter.mp he).1
    have q := List.all_eq_true.mp private_valid e hp
    simpa using q
  exact h4 h high free (privateDeaths h) hv cover.1 cover.2

#print axioms smallCover
#print axioms chart_exclusion
end Row353

