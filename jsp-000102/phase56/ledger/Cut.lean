import Physical
namespace Row353
set_option maxRecDepth 200000
set_option maxHeartbeats 5000000

theorem pairTable : pairList = [(515,523),(523,521),(523,586),(516,524),(524,521),(524,650),(516,515),(524,523),(589,586),(653,650),(523,589),(524,653),(6,14),(14,521),(6,38),(6,515),(14,523),(6,516),(14,524),(521,543),(591,586),(655,650),(523,591),(524,655),(591,589),(655,653)] := by decide +kernel

private theorem central : ∀ x0 x1 x2 x3 x4 x5 x6 x7 x8 : Bool,
  (xor x3 x6).toNat + (xor x6 x5).toNat + (xor x4 x7).toNat + (xor x7 x5).toNat + (xor x4 x3).toNat + (xor x7 x6).toNat + (xor x0 x1).toNat + (xor x1 x5).toNat + (xor x0 x2).toNat + (xor x0 x3).toNat + (xor x1 x6).toNat + (xor x0 x4).toNat + (xor x1 x7).toNat + (xor x5 x8).toNat + 2*((!x0).toNat + (!x1).toNat + (!x2).toNat + (!x3).toNat + (!x4).toNat + (!x5).toNat + (!x8).toNat) + (!x6).toNat + (!x7).toNat ≤ 3*((!x0).toNat + (!x1).toNat + (!x2).toNat + (!x3).toNat + (!x4).toNat + (!x5).toNat + (!x6).toNat + (!x7).toNat + (!x8).toNat)+6 := by decide +kernel

private theorem branch3 : ∀ x0 x1 x2 x3 : Bool,
  (xor x0 x1).toNat + (xor x0 x2).toNat + (xor x0 x3).toNat + (xor x1 x2).toNat + (xor x1 x3).toNat + (xor x2 x3).toNat + 2*((!x1).toNat + (!x2).toNat + (!x3).toNat) ≤ 3*((!x1).toNat + (!x2).toNat + (!x3).toNat)+2+(!x0).toNat := by decide +kernel

private theorem filter_total {α : Type} (xs : List α) (p : α → Bool) :
    (xs.filter p).length=total xs p := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih => cases h : p x <;> simp [List.filter,h,total] at * <;> omega

theorem cutAccounting (g : Graph) :
    total pairList (cut g) + 2*(privateDeaths g).length ≤ 3*(deaths g).length+10 := by
  have a := central (g 6) (g 14) (g 38) (g 515) (g 516) (g 521) (g 523) (g 524) (g 543)
  have b := branch3 (g 523) (g 586) (g 589) (g 591)
  have c := branch3 (g 524) (g 650) (g 653) (g 655)
  rw [pairTable]
  simp only [privateDeaths,deaths,privateEdges,support,filter_total,total,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero,cut,Bool.xor_comm] at *
  omega

theorem physicalDichotomy (g : Graph) (hc : ∀ f∈faces, full g f=false)
    (ho : ∀ f∈faces, odd (source g) f=true) :
    total faces (full (unionGraph g)) ≤ 3*(deaths g).length ∨
    (privateDeaths g).length≤4 ∧ (∀ f∈faces, empty g f=true → ∃ e∈privateDeaths g, e∈sides f) := by
  have h := cutAccounting g
  have t := full_bound g hc ho
  by_cases hh : (privateDeaths g).length≤4
  · exact Or.inr ⟨hh,empty_coverage g ho⟩
  · left; omega

#print axioms physicalDichotomy
end Row353
