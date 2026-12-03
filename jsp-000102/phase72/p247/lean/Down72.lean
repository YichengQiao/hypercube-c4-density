import ColumnGroup71
namespace Down72
open Holes68 Holes68.Physical LocalCaps63 ColumnGroup71
def order : List Nat := (List.range 64).flatMap fun x=>
  (List.range 6).flatMap fun i=>
    let z:=2^i
    let e:=32*i+x%z+(x/(2*z))*z
    if x.testBit i then [] else [e,192+e]
theorem rangeOrder (x : Nat) (h : x<384) : x∈order := by
  have check : (List.range 384).all (fun e=>decide (e∈order))=true := by native_decide
  exact of_decide_eq_true (List.all_eq_true.mp check x (List.mem_range.mpr h))
def taken (a b : Mask) (e : Nat) := if e<192 then a e else b (e-192)
def lit (e : Nat) : Literal := if e<192 then (.basic (.atom (.lo e)),true)
  else (.basic (.atom (.hi (e-192))),true)
def block (w : Nat) := (order.filter (fun e=> !(w.testBit e))).map lit
def contained (w : Nat) (a b : Mask) := ∀e, e<384 → taken a b e=true → w.testBit e=true
theorem outside (w h j : Nat) (a b : Mask) (hn : ¬ contained w a b) :
    (block w).any (hit (evaluate h j a b))=true := by
  apply Classical.byContradiction
  intro t
  apply hn
  intro e he ha
  apply Classical.byContradiction
  intro r
  apply t
  apply List.any_eq_true.mpr
  refine ⟨lit e, List.mem_map.mpr ⟨e, List.mem_filter.mpr ⟨rangeOrder e he, ?_⟩,rfl⟩,?_⟩
  · cases hw:w.testBit e <;> simp_all
  · by_cases s:e<192 <;> simpa [s,lit,evaluate,hit,interp,truth,taken] using ha

structure Item where
  sheet : Sheet
  words : List Nat
def item (p : Sheet) (ws : String) : Item := ⟨p,(rows ws).flatten⟩
def accepts (u : Item) :=
    let p := u.sheet
    checked p.board && (p.lines.all (okay p.board.holes p.goals) &&
       decide (p.board.full.map (List.map (meaning p)) =
              p.lines.map (clause p.board.holes p.goals) ++ u.words.map block))

theorem covers (u : Item) (hp : accepts u=true) (g : List Nat) (mem : g∈u.sheet.goals)
    (a b : Mask) (free : squareFree u.sheet.board.holes a b) (hg : goalsMet g a b) :
    ∃w∈u.words, contained w a b := by
  apply Classical.byContradiction
  intro r
  obtain ⟨j,hj,rfl⟩:=List.getElem_of_mem mem
  simp only [accepts,Bool.and_eq_true,decide_eq_true_eq] at hp
  let p:=u.sheet
  apply fullUnsat p.board hp.1 (fun i=>evaluate p.board.holes j a b (named p i))
  intro cl hc
  have z : cl.map (meaning p)∈p.board.full.map (List.map (meaning p)) :=
    List.mem_map.mpr ⟨cl,hc,rfl⟩
  rw [hp.2.2] at z
  have s : (cl.map (meaning p)).any (hit (evaluate p.board.holes j a b))=true := by
    rcases List.mem_append.mp z with z|z
    · obtain ⟨v,hr,e⟩:=List.mem_map.mp z
      rw [←e]
      exact satisfied p.board.holes j p.goals a b hj free hg v (List.all_eq_true.mp hp.2.1 v hr)
    · obtain ⟨v,hr,e⟩:=List.mem_map.mp z
      rw [←e]
      exact outside _ _ _ _ _ (fun ht=>r ⟨v,hr,ht⟩)
  obtain ⟨lit₀,hm,hh⟩:=List.any_eq_true.mp s
  obtain ⟨v,hv,rfl⟩:=List.mem_map.mp hm
  exact ⟨v,hv,beq_iff_eq.mp hh⟩
#print axioms covers
def size (a : Mask) := ((List.range 192).filter a).length
def upper (w : Nat) := fun e => w.testBit (192+e)
def bounded (u : Item) := u.words.all fun w=>
  decide (size w.testBit≤124 ∧ size (upper w)≤124)
theorem smaller (a b : Mask) (xs : List Nat)
    (hs : ∀x∈xs, a x=true → b x=true) : (xs.filter a).length≤(xs.filter b).length := by
  induction xs with
  | nil => simp
  | cons t xs ih =>
    have v:=hs t (by simp)
    have z:=ih (fun x h=>hs x (by simp [h]))
    cases h:a t <;> cases k:b t <;> simp_all <;> omega
theorem split (u : Item) (hp : accepts u=true) (hb : bounded u=true)
    (g : List Nat) (mem : g∈u.sheet.goals)
    (a b : Mask) (free : squareFree u.sheet.board.holes a b) (hg : goalsMet g a b)
    (total : size a+size b=247) :
    (size a=123 ∧ size b=124) ∨ (size a=124 ∧ size b=123) := by
  obtain ⟨w,hw,hh⟩:=covers u hp g mem a b free hg
  have s : size w.testBit≤124 ∧ size (upper w)≤124 :=
    of_decide_eq_true (List.all_eq_true.mp hb w hw)
  have va : size a ≤ size w.testBit := by
    apply smaller
    intro x hx h
    have z:=List.mem_range.mp hx
    exact hh x (by omega) (by simpa [taken,z] using h)
  have vb : size b ≤ size (upper w) := by
    apply smaller
    intro x hx h
    have z:=List.mem_range.mp hx
    have k : ¬192+x<192 := by omega
    exact hh (192+x) (by omega) (by rw [taken, if_neg k, show 192+x-192=x by omega]; exact h)
  omega
#print axioms split
end Down72
