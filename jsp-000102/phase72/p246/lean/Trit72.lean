import ColumnGroup71
namespace Trit72
open Holes68 Holes68.Physical ColumnGroup71 LocalCaps63
set_option maxHeartbeats 800000
def order := (List.range 64).flatMap fun x=>
  (List.range 6).filterMap fun i=> if x.testBit i then none else some (slot i x)
theorem allSlots (e : Nat) (h : e<192) : e∈order := by
  have c : ids.all (fun x=>decide (x∈order))=true := by native_decide
  exact of_decide_eq_true (List.all_eq_true.mp c e (List.mem_range.mpr h))
inductive Key where
| basic (v : Tag)
| two (e : Nat)
deriving DecidableEq, BEq
abbrev Bit := Key × Bool
def ev (h j : Nat) (a b : Mask) : Key → Bool
| .basic v => evaluate h j a b v
| .two e => a e && b e
def yes (v : Key→Bool) (t : Bit) := v t.1 == t.2
def lift1 (t : Literal) : Bit := (.basic t.1,t.2)
def lo (e : Nat) : Bit := (.basic (.basic (.atom (.lo e))),true)
def hi (e : Nat) : Bit := (.basic (.basic (.atom (.hi e))),true)
def both (e : Nat) : Bit := (.two e,true)
def guard (z : Nat) : List Bit := [(.two (z/2),false), if z%2=0 then lo (z/2) else hi (z/2)]
theorem okGuard (h j z : Nat) (a b : Mask) : (guard z).any (yes (ev h j a b))=true := by
  unfold guard
  split <;> cases p:a (z/2) <;> cases q:b (z/2) <;>
    simp [p,q,yes,ev,lo,hi,evaluate,interp,truth]

def cnt (a b : Mask) (e : Nat) := (a e).toNat + (b e).toNat
def target (w e : Nat) := (w.testBit e).toNat + (w.testBit (192+e)).toNat
def dominated (w : Nat) (a b : Mask) := ∀e, e<192 → cnt a b e≤target w e
def over (h e v : Nat) : List Bit :=
  if v=0 then [lo e,hi e] else if v=1 ∧ act h e=false then [both e] else []
def block (h w : Nat) := order.flatMap fun e=>over h e (target w e)

theorem excess (h j e v : Nat) (a b : Mask) (free : squareFree h a b)
    (he : e<192) (large : cnt a b e>v) :
    (over h e v).any (yes (ev h j a b))=true := by
  have t:=((physical ids faces ends a b h.testBit).mp free).2.2 e (List.mem_range.mpr he)
  change act h e=true → a e=true → b e=false at t
  have r : v=0 ∨ v=1 := by
    cases p:a e <;> cases q:b e <;> simp [cnt,p,q] at large <;> omega
  rcases r with rfl|rfl <;> cases p:a e <;> cases q:b e <;> cases s:act h e <;>
    simp [p,q,s,cnt,over,yes,ev,lo,hi,both,evaluate,interp,truth] at t large ⊢

theorem outside (h j w : Nat) (a b : Mask) (free : squareFree h a b) (bad : ¬dominated w a b) :
    (block h w).any (yes (ev h j a b))=true := by
  apply Classical.byContradiction
  intro t
  apply bad
  intro e he
  apply Classical.byContradiction
  intro r
  obtain ⟨x,hx,hh⟩:=List.any_eq_true.mp (excess h j e (target w e) a b free he (by omega))
  apply t
  exact List.any_eq_true.mpr ⟨x,List.mem_flatMap.mpr ⟨e,allSlots e he,hx⟩,hh⟩

structure Item where
  sheet : Sheet
  extra : Array Nat
  guards : List Nat
  words : List Nat
def item (s : Sheet) (xs gs ws : String) : Item :=
  ⟨s,(rows xs).flatten.toArray,(rows gs).flatten,(rows ws).flatten⟩
def key (u : Item) (i : Nat) :=
  if i≤u.sheet.tags.size then Key.basic (named u.sheet i)
  else .two (u.extra[i-1-u.sheet.tags.size]?.getD 0)
def decode1 (u : Item) (z : Int) : Bit := (key u z.natAbs,decide (0<z))
def accepts (u : Item) :=
  let p:=u.sheet
  checked p.board && (p.lines.all (okay p.board.holes p.goals) &&
    decide (p.board.full.map (List.map (decode1 u)) =
      (p.lines.map fun r=>(clause p.board.holes p.goals r).map lift1) ++
        (u.guards.map guard ++ u.words.map (block p.board.holes))))
theorem covers (u : Item) (hp : accepts u=true) (g : List Nat) (mem : g∈u.sheet.goals)
    (a b : Mask) (free : squareFree u.sheet.board.holes a b) (hg : goalsMet g a b) :
    ∃w∈u.words, dominated w a b := by
  apply Classical.byContradiction
  intro r
  obtain ⟨j,hj,rfl⟩:=List.getElem_of_mem mem
  simp only [accepts,Bool.and_eq_true,decide_eq_true_eq] at hp
  let p:=u.sheet
  apply fullUnsat p.board hp.1 (fun i=>ev p.board.holes j a b (key u i))
  intro cl hc
  have z : cl.map (decode1 u)∈p.board.full.map (List.map (decode1 u)) :=
    List.mem_map.mpr ⟨cl,hc,rfl⟩
  rw [hp.2.2] at z
  have s : (cl.map (decode1 u)).any (yes (ev p.board.holes j a b))=true := by
    rcases List.mem_append.mp z with z|z
    · obtain ⟨v,hr,e⟩:=List.mem_map.mp z
      rw [←e]
      obtain ⟨t,ht,ok⟩:=List.any_eq_true.mp (satisfied p.board.holes j p.goals a b hj free hg v
         (List.all_eq_true.mp hp.2.1 v hr))
      exact List.any_eq_true.mpr ⟨lift1 t,List.mem_map.mpr ⟨t,ht,rfl⟩,ok⟩
    · rcases List.mem_append.mp z with z|z
      · obtain ⟨v,_,e⟩:=List.mem_map.mp z
        rw [←e]
        exact okGuard _ _ _ _ _
      · obtain ⟨v,hv,e⟩:=List.mem_map.mp z
        rw [←e]
        exact outside _ _ _ _ _ free (fun t=>r ⟨v,hv,t⟩)
  obtain ⟨lit₀,hm,hh⟩:=List.any_eq_true.mp s
  obtain ⟨v,hv,rfl⟩:=List.mem_map.mp hm
  exact ⟨v,hv,beq_iff_eq.mp hh⟩
#print axioms covers
end Trit72
