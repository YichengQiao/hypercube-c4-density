import BatchData

namespace ShoreBatch57
open Wedge56

theorem from_tables (h : boards.all valid=true) (s : Bool) (x : Nat) (hx : x<128)
    (ho : oldPoint x=false) (g : Graph) (ha : Agrees s x g)
    (hf : ∀q∈faces,full g q=0) : countEdges g≤682 := by
  have hpair : (s,x)∈permitted := by
    apply List.mem_flatMap.mpr
    refine ⟨s,by cases s <;> simp,?_⟩
    exact List.mem_map.mpr ⟨x,List.mem_filter.mpr ⟨List.mem_range.mpr hx,by simp [ho]⟩,rfl⟩
  rw [← coverage] at hpair
  obtain ⟨c,hm,eq⟩ := List.mem_map.mp hpair
  have hs : c.side = s := congrArg Prod.fst eq
  have hz : c.point = x := congrArg Prod.snd eq
  exact upper c (List.all_eq_true.mp h c hm) g (by simpa only [hs,hz] using ha) hf

end ShoreBatch57
