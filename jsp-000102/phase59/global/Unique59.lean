import Global59

namespace Unique59
open Triangle59 DenseTriangle59
set_option maxRecDepth 10000
set_option maxHeartbeats 500000

private theorem weakTotal (l : List α) (f g : α→Nat) (hle : ∀z∈l,f z≤g z) :
    total l f≤total l g := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons a l ih => exact Nat.add_le_add (hle a (by simp)) (ih (fun b hb=>hle b (by simp [hb])))

private theorem strictTotal (l : List α) (f g : α→Nat) (pt : α)
    (hp : pt∈l) (he : f pt<g pt) (hle : ∀z∈l,f z≤g z) : total l f<total l g := by
  induction l with
  | nil => simp at hp
  | cons a l ih =>
    have ha:=hle a (by simp)
    have bg (b) (hb : b∈l) := hle b (by simp [hb])
    rcases List.mem_cons.mp hp with h | h
    · subst a
      have su := weakTotal l f g bg
      exact Nat.add_lt_add_of_lt_of_le he su
    · exact Nat.add_lt_add_of_le_of_lt ha (ih h bg)
private theorem sixTotal (l : List α) : total l (fun _=>6)=6*l.length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    change 6+total l (fun _=>6)=6*(l.length+1)
    omega

private theorem tight (t : Tournament59.Tour) (sm : ∀x,Tournament59.score t x≤6)
    (v : V) (s : Nat) (hs : s ∈ Tournament59.through v) : Tournament59.score t (Tournament59.takeSide s)=6 := by
  have bound:=sm (Tournament59.takeSide s)
  by_cases eq : Tournament59.score t (Tournament59.takeSide s)=6
  · exact eq
  · have lt : Tournament59.score t (Tournament59.takeSide s)<6 := by omega
    have bad:=strictTotal (Tournament59.through v) (fun w=>Tournament59.score t (Tournament59.takeSide w))
      (fun _=>6) s hs lt (fun k _=>sm _)
    rw [sixTotal,Tournament59.num,Tournament59.tripleSum,Tournament59.regularOfCuts t sm v] at bad
    omega

private theorem triplesHaveVertex : ∀ s ∈ Tournament59.triples, ∃ v : V, s∈Tournament59.through v := by
  let vs : List V := [0,1,2,3,4,5,6]
  have h : Tournament59.triples.all (fun s => vs.any (fun v=>decide (s∈Tournament59.through v)))=true := by decide
  intro s hs
  obtain ⟨v,_,hv⟩:=List.any_eq_true.mp (List.all_eq_true.mp h s hs)
  exact ⟨v,of_decide_eq_true hv⟩
private theorem chooseTriple : ∀ (i j : V) (a b : Bool), i≠j →
    ∃ s ∈ Tournament59.triples, Tournament59.takeSide s i=a ∧ Tournament59.takeSide s j=b := by decide
private theorem doubleSwitch : ∀ x y : Bool,xor (xor x y) y=x := by decide
private theorem pointBound (g : Nat→Bool) (m : Marks) (hm : goodMarks g m) (x : V→Bool)
    (p : P) (hp:p∈pairs) : hit m x p≤denseAt g (lower x) p := by
  unfold hit denseAt
  rw [lower_bit,lower_bit]
  by_cases h:x p.1=m p.1 p.2
  · by_cases k:x p.2=m p.2 p.1
    · simp [h,k,hm p hp]
    · rw [beq_false_of_ne k];simp
  · rw [beq_false_of_ne h];simp

def unique (g : Nat→Bool) (m : Marks) : Prop := ∀ p∈pairs,∀ a b : Bool,
  (129≤sqSize g p.1 p.2 a b ↔ a=m p.1 p.2 ∧ b=m p.2 p.1)

theorem uniqueOfCap (g : Nat→Bool) (m : Marks) (hm : goodMarks g m)
    (small : ∀ v : Nat,v<128 → total pairs (denseAt g v)≤6) : unique g m := by
  have sm (x : V→Bool) := Nat.le_trans (Global59.markedBound g m hm x) (small (lower x) (lower_lt x))
  have op := Global59.normalizedOpposite m (Global59.trianglesNegative m sm)
  have sc (y : V→Bool) : Tournament59.score (Global59.tournament m) y =
      score m (fun i=>xor (y i) (Global59.gauge m i)) :=
    (Tournament59.markScore _ op y).symm.trans (Global59.switchingScore m y)
  have ts (y : V→Bool) : Tournament59.score (Global59.tournament m) y≤6 := by
    rw [sc];exact sm _
  intro p hp a b
  constructor
  · intro dense
    let i:=p.1
    let j:=p.2
    have ne : i≠j := Fin.ne_of_lt ((allPairs.2 i j).mp hp)
    obtain ⟨s,hs,ha,hb⟩:=chooseTriple i j (xor a (Global59.gauge m i)) (xor b (Global59.gauge m j)) ne
    obtain ⟨v,hv⟩:=triplesHaveVertex s hs
    let x : V→Bool := fun k=>xor (Tournament59.takeSide s k) (Global59.gauge m k)
    have sa : x p.1=a := (congrArg (fun t=>xor t (Global59.gauge m i)) ha).trans (doubleSwitch _ _)
    have sb : x p.2=b := (congrArg (fun t=>xor t (Global59.gauge m j)) hb).trans (doubleSwitch _ _)
    have high : score m x=6 := ((sc (Tournament59.takeSide s)).symm).trans
      (tight (Global59.tournament m) ts v s hv)
    have one : denseAt g (lower x) p=1 := by simp [denseAt,lower_bit,sa,sb,dense]
    by_cases ok : a=m p.1 p.2 ∧ b=m p.2 p.1
    · exact ok
    · have no : hit m x p=0 := by
        unfold hit
        rw [sa,sb]
        by_cases aa : a=m p.1 p.2
        · have bb : b≠m p.2 p.1 := fun hh => ok ⟨aa,hh⟩
          rw [beq_false_of_ne bb];simp
        · rw [beq_false_of_ne aa];simp
      have diff : hit m x p<denseAt g (lower x) p := by omega
      have bad := strictTotal pairs (hit m x) (denseAt g (lower x)) p hp diff (pointBound g m hm x)
      change score m x < _ at bad
      have cap := small (lower x) (lower_lt x)
      omega
  · rintro ⟨rfl,rfl⟩;exact hm p hp

/-- With heavy axis 7, the physical dichotomy. Its second branch asserts
    exactly one qualifying quadrant in each normal pair and a single coordinate
    switch normalizing all 21 marks to a regular tournament. -/
theorem physicalDichotomy (g : Nat→Bool) (he : Dense59.count Dense59.edges g=683)
    (light : ∀ i : V,Dense59.count Dense59.edges (Dense59.axis g i.val)=85) :
    (∃ v : Nat,v<128 ∧ 7≤total pairs (denseAt g v)) ∨
      (unique g (canonical g) ∧
       (∀ p∈pairs,Global59.norm (canonical g) p.2 p.1 = !(Global59.norm (canonical g) p.1 p.2)) ∧
       ∀ i,Tournament59.outdegree (Global59.tournament (canonical g)) i=3) := by
  by_cases high : ∃ v : Nat,v<128 ∧ 7≤total pairs (denseAt g v)
  · exact Or.inl high
  · have sm (v : Nat) (hv:v<128) : total pairs (denseAt g v)≤6 := by
      by_cases hh : 7≤total pairs (denseAt g v)
      · exact False.elim (high ⟨v,hv,hh⟩)
      · omega
    have good:=canonicalGood g he light
    exact Or.inr ⟨uniqueOfCap g _ good sm,Global59.physicalRegular g _ good sm⟩

#print axioms uniqueOfCap
#print axioms physicalDichotomy
end Unique59
