import Full0
import Full1
import Full2
import Full3
import Full4
import Full5
import Full6
import Full7
import Full8
import Full9
import Full10
import Full11
import Full12
import Full13
import Full14
import Full15
import Full16
import Full17
import Full18
import Full19
import Full20
import Full21
import Full22
import Full23
import Full24
import Full25
import Full26
import Full27
import Full28
import Full29
import Full30
import Full31
import Full32
import Full33
import Full34
import Full35
import Full36
import Full37
import Full38
import Full39
import Full40
import Full41
import Full42
import Full43
import Full44
import Full45
import Full46
import Full47
import Full48
import Full49
import Full50
import Full51
import Full52
import Full53
import Full54
import Full55
import Full56
import Full57
import Full58
import Full59
import Full60
import Full61
import Full62
import Full63
namespace MixKernel92
set_option maxRecDepth 5000
set_option maxHeartbeats 5000000
abbrev Board := Nat × Dense
noncomputable def boards : List Board :=
  [(C0.count,C0.full),
   (C1.count,C1.full),
   (C2.count,C2.full),
   (C3.count,C3.full),
   (C4.count,C4.full),
   (C5.count,C5.full),
   (C6.count,C6.full),
   (C7.count,C7.full),
   (C8.count,C8.full),
   (C9.count,C9.full),
   (C10.count,C10.full),
   (C11.count,C11.full),
   (C12.count,C12.full),
   (C13.count,C13.full),
   (C14.count,C14.full),
   (C15.count,C15.full),
   (C16.count,C16.full),
   (C17.count,C17.full),
   (C18.count,C18.full),
   (C19.count,C19.full),
   (C20.count,C20.full),
   (C21.count,C21.full),
   (C22.count,C22.full),
   (C23.count,C23.full),
   (C24.count,C24.full),
   (C25.count,C25.full),
   (C26.count,C26.full),
   (C27.count,C27.full),
   (C28.count,C28.full),
   (C29.count,C29.full),
   (C30.count,C30.full),
   (C31.count,C31.full),
   (C32.count,C32.full),
   (C33.count,C33.full),
   (C34.count,C34.full),
   (C35.count,C35.full),
   (C36.count,C36.full),
   (C37.count,C37.full),
   (C38.count,C38.full),
   (C39.count,C39.full),
   (C40.count,C40.full),
   (C41.count,C41.full),
   (C42.count,C42.full),
   (C43.count,C43.full),
   (C44.count,C44.full),
   (C45.count,C45.full),
   (C46.count,C46.full),
   (C47.count,C47.full),
   (C48.count,C48.full),
   (C49.count,C49.full),
   (C50.count,C50.full),
   (C51.count,C51.full),
   (C52.count,C52.full),
   (C53.count,C53.full),
   (C54.count,C54.full),
   (C55.count,C55.full),
   (C56.count,C56.full),
   (C57.count,C57.full),
   (C58.count,C58.full),
   (C59.count,C59.full),
   (C60.count,C60.full),
   (C61.count,C61.full),
   (C62.count,C62.full),
   (C63.count,C63.full)]

private def checked : List Board → Prop
  | [] => True
  | q::qs => (∀ v, ¬Model q.1 q.2 v) ∧ checked qs
private theorem member (qs : List Board) (q : Board) (h : checked qs)
    (mem : q ∈ qs) : ∀ v, ¬Model q.1 q.2 v := by
  induction qs with
  | nil => simp at mem
  | cons a xs ih =>
    rcases List.mem_cons.mp mem with e|m
    · exact e.symm ▸ h.1
    · exact ih h.2 m
private theorem done : checked boards :=
  ⟨C0.noModel,
   C1.noModel,
   C2.noModel,
   C3.noModel,
   C4.noModel,
   C5.noModel,
   C6.noModel,
   C7.noModel,
   C8.noModel,
   C9.noModel,
   C10.noModel,
   C11.noModel,
   C12.noModel,
   C13.noModel,
   C14.noModel,
   C15.noModel,
   C16.noModel,
   C17.noModel,
   C18.noModel,
   C19.noModel,
   C20.noModel,
   C21.noModel,
   C22.noModel,
   C23.noModel,
   C24.noModel,
   C25.noModel,
   C26.noModel,
   C27.noModel,
   C28.noModel,
   C29.noModel,
   C30.noModel,
   C31.noModel,
   C32.noModel,
   C33.noModel,
   C34.noModel,
   C35.noModel,
   C36.noModel,
   C37.noModel,
   C38.noModel,
   C39.noModel,
   C40.noModel,
   C41.noModel,
   C42.noModel,
   C43.noModel,
   C44.noModel,
   C45.noModel,
   C46.noModel,
   C47.noModel,
   C48.noModel,
   C49.noModel,
   C50.noModel,
   C51.noModel,
   C52.noModel,
   C53.noModel,
   C54.noModel,
   C55.noModel,
   C56.noModel,
   C57.noModel,
   C58.noModel,
   C59.noModel,
   C60.noModel,
   C61.noModel,
   C62.noModel,
   C63.noModel,True.intro⟩

theorem length_eq : boards.length = 64 := rfl
noncomputable def board (i : Fin 64) : Board := boards[i.val]'(by rw [length_eq];exact i.isLt)
theorem all (i : Fin 64) (v : Nat → Bool) : ¬ Model (board i).1 (board i).2 v :=
  member _ _ done (List.getElem_mem _) v
theorem indexControl : present C39.count C39.full (.row 3272 [-8,-13,72,125]) = true ∧
    present C39.count C39.full (.row 3272 [-8,-13,72,-125]) = false ∧
    present C39.count C39.full (.row 3287 [-8,-13,72,125]) = false ∧
    present C39.count C39.full (.row 0 []) = false := by decide +kernel
#print axioms indexControl
#print axioms all
end MixKernel92
