import Cases85
namespace Minima85

def low {α : Type} (v : α → Nat) (xs : List α) : List α :=
  xs.filter (fun i => v i == 13)

theorem total {α : Type} (v : α → Nat) (xs : List α)
    (h : ∀ i ∈ xs, 13 ≤ v i ∧ v i % 2 = 1) :
    15 * xs.length ≤ (xs.map v).sum + 2 * (low v xs).length := by
  induction xs with
  | nil => simp [low]
  | cons x xs ih =>
    have a := h x (by simp)
    have b := ih (fun i hi => h i (by simp [hi]))
    by_cases c : v x = 13
    · simp [low, c] at b ⊢
      omega
    · simp [low, c] at b ⊢
      omega

theorem three {α : Type} (v : α → Nat) (xs : List α)
    (hn : xs.Nodup) (h8 : xs.length = 8) (hs : (xs.map v).sum = 114)
    (h : ∀ i ∈ xs, 13 ≤ v i ∧ v i % 2 = 1) :
    ∃ ys : List α, ys.length = 3 ∧ ys.Nodup ∧ ∀ i ∈ ys, i ∈ xs ∧ v i = 13 := by
  have q := total v xs h
  have r : 3 ≤ (low v xs).length := by omega
  let L := (low v xs).take 3
  refine ⟨L, ?_, ?_, ?_⟩
  · simp [L, Nat.min_eq_left r]
  · exact (List.take_sublist 3 _).nodup ((List.filter_sublist).nodup hn)
  · intro i hi
    have e : i ∈ low v xs := (List.take_sublist 3 _).subset hi
    simpa [low] using e

open Core75 Fold75 Shared78 Defect80 Parity81 Threshold81
theorem pivot (g:Graph)(d:scaled g=456)(e:edgeCount g=683)(m:∀i,13≤value g i)
    (smallSide:Axis→Prop)
    (noTrio:∀ys:List Axis,ys.length=3→ys.Nodup→(∀i∈ys,value g i=13 ∧ smallSide i)→False):
    ∃i,value g i=13 ∧ ¬ smallSide i:=by
  obtain ⟨n,t,_,s,v⟩:=physical g
  have u:(axes.map (value g)).sum=114:=by
    change Core75.total axes (value g)=114
    omega
  obtain ⟨ys,l,h,w⟩:=three (value g) axes (by decide +kernel) rfl u
    (fun i _=> ⟨m i,by have z:=v i;omega⟩)
  apply Classical.byContradiction;intro no
  apply noTrio ys l h;intro i hi
  have x:=(w i hi).2
  exact ⟨x,Classical.byContradiction (fun z=>no ⟨i,x,z⟩)⟩
#print axioms pivot
#print axioms three
end Minima85
