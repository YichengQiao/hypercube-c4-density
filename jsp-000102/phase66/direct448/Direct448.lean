import StarPrice66

namespace Direct448
open StarPrice66
set_option maxRecDepth 50000

abbrev Local := Nat × Nat × Int

def localize (groups : List Group) (v : Nat) : List Local :=
  groups.map (fun p => (p.1,p.2.1,
    ((p.2.2.filter (fun r => belongs p.1 p.2.1 r.1 v)).map Prod.snd).sum))

def ordinary (terms : List Local) (w : Nat) : Int :=
  (terms.map (fun p => Int.ofNat (entry p.1 p.2.1 w)*p.2.2)).sum

theorem ordinary_eq (groups : List Group) (v w : Nat) :
    ordinary (localize groups v) w = direct groups v w := by
  simp [ordinary,localize,direct,List.map_map, Function.comp_def]

def site (groups : List Group) (vb : Nat × Int) : Bool :=
  let terms := localize groups vb.1
  let scores := (words.filter (allowed vb.1)).map (ordinary terms)
  (scores.all (fun s => decide (s ≤ vb.2))) && scores.contains vb.2

def checked (groups : List Group) (caps : List Int) : Bool :=
  (caps.length == vs.length) && ((vs.zip caps).all (site groups))

theorem upper (groups : List Group) (caps : List Int) (ok : checked groups caps = true)
    (v : Nat) (b : Int) (point : (v,b) ∈ vs.zip caps)
    (w : Nat) (listed : w ∈ words) (legal : allowed v w = true) :
    direct groups v w ≤ b := by
  simp only [checked, Bool.and_eq_true] at ok
  have atSite := List.all_eq_true.mp ok.2 (v,b) point
  simp only [site, Bool.and_eq_true] at atSite
  have hw : w ∈ words.filter (allowed v) := List.mem_filter.mpr ⟨listed,legal⟩
  have h := List.all_eq_true.mp atSite.1 _ (List.mem_map_of_mem hw)
  simpa [ordinary_eq] using h

theorem optimum (groups : List Group) (caps : List Int) (ok : checked groups caps = true)
    (v : Nat) (b : Int) (point : (v,b) ∈ vs.zip caps) :
    ∃ w ∈ words, allowed v w = true ∧ direct groups v w = b := by
  simp only [checked, Bool.and_eq_true] at ok
  have atSite := List.all_eq_true.mp ok.2 (v,b) point
  simp only [site, Bool.and_eq_true] at atSite
  have eq := List.mem_of_elem_eq_true atSite.2
  obtain ⟨w,hw,h⟩ := List.mem_map.mp eq
  exact ⟨w,(List.mem_filter.mp hw).1,(List.mem_filter.mp hw).2,by simpa [ordinary_eq] using h⟩

#print axioms upper
#print axioms optimum
end Direct448
