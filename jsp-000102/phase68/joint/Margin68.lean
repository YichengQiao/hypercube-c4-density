import Std
namespace Margin68
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000

/-- One edge vector per row, in ascending order. These are the nine possibilities
    for any 246 horizontal edges in six columns after the one- and four-column bounds. -/
def patterns : List (List Nat) :=
  [[40,40,40,40,43,43],[40,40,40,41,42,43],[39,41,41,41,41,43],
   [40,40,41,41,41,43],[40,40,40,42,42,42],[39,41,41,41,42,42],
   [40,40,41,41,42,42],[40,41,41,41,41,42],[41,41,41,41,41,41]]

private theorem fiveTable (a b c d e f : Fin 5) :
    a ≤ b → b ≤ c → c ≤ d → d ≤ e → e ≤ f →
    a.val+b.val+c.val+d.val+e.val+f.val=12 → c.val+d.val+e.val+f.val≤10 →
    [39+a.val,39+b.val,39+c.val,39+d.val,39+e.val,39+f.val]∈patterns := by
  native_decide +revert

/-- Covers all natural edge counts, regardless of any opposite graph. -/
theorem all246 (a b c d e f : Nat)
    (ab:a≤b) (bc:b≤c) (cd:c≤d) (de:d≤e) (ef:e≤f)
    (axis:f≤43) (four:c+d+e+f≤166) (total:a+b+c+d+e+f=246) :
    [a,b,c,d,e,f]∈patterns := by
  have amin : 39≤a := by omega
  let aa : Fin 5 := ⟨a-39,by omega⟩
  let bb : Fin 5 := ⟨b-39,by omega⟩
  let cc : Fin 5 := ⟨c-39,by omega⟩
  let dd : Fin 5 := ⟨d-39,by omega⟩
  let ee : Fin 5 := ⟨e-39,by omega⟩
  let ff : Fin 5 := ⟨f-39,by omega⟩
  have h := fiveTable aa bb cc dd ee ff
  simp only [aa,bb,cc,dd,ee,ff,Fin.mk_le_mk] at h
  have out := h (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have cancel (x : Nat) (hh : 39 ≤ x) : 39+(x-39)=x := by omega
  simpa only [cancel a (by omega),cancel b (by omega),cancel c (by omega),
    cancel d (by omega),cancel e (by omega),cancel f (by omega)] using out

/-- k is the smaller half of eleven holes. Small and large horizontal sheets
    have 80 and 32 ambient slots per horizontal direction family/vertical column.
    The 132-edge Q6 upper bound controls the larger sheet. -/
theorem fourOrFive (k small large : Nat) (order:k≤11-k)
    (slots:small≤80+5*k) (cube:large≤100+(11-k))
    (need:205≤small+large) : k=4 ∨ k=5 := by omega

/-- The distinguished near direction is chosen smallest. -/
theorem fiveNeed (a b c d e f : Nat)
    (ab:a≤b) (bc:b≤c) (cd:c≤d) (de:d≤e) (ef:e≤f)
    (total:a+b+c+d+e+f=246) : 205≤b+c+d+e+f := by omega

#print axioms all246
#print axioms fourOrFive
#print axioms fiveNeed
def patterns245 : List (List Nat) :=
  [[39,40,40,40,43,43],[39,40,40,41,42,43],[40,40,40,40,42,43],
   [38,41,41,41,41,43],[39,40,41,41,41,43],[40,40,40,41,41,43],
   [39,40,40,42,42,42],[38,41,41,41,42,42],[39,40,41,41,42,42],
   [40,40,40,41,42,42],[39,41,41,41,41,42],[40,40,41,41,41,42],
   [40,41,41,41,41,41]]

private theorem sixTable (a b c d e f : Fin 6) :
    a ≤ b → b ≤ c → c ≤ d → d ≤ e → e ≤ f →
    a.val+b.val+c.val+d.val+e.val+f.val=17 → c.val+d.val+e.val+f.val≤14 →
    [38+a.val,38+b.val,38+c.val,38+d.val,38+e.val,38+f.val]∈patterns245 := by
  native_decide +revert

theorem all245 (a b c d e f : Nat)
    (ab:a≤b) (bc:b≤c) (cd:c≤d) (de:d≤e) (ef:e≤f)
    (axis:f≤43) (four:c+d+e+f≤166) (total:a+b+c+d+e+f=245) :
    [a,b,c,d,e,f]∈patterns245 := by
  have amin : 38≤a := by omega
  let aa : Fin 6 := ⟨a-38,by omega⟩
  let bb : Fin 6 := ⟨b-38,by omega⟩
  let cc : Fin 6 := ⟨c-38,by omega⟩
  let dd : Fin 6 := ⟨d-38,by omega⟩
  let ee : Fin 6 := ⟨e-38,by omega⟩
  let ff : Fin 6 := ⟨f-38,by omega⟩
  have h := sixTable aa bb cc dd ee ff
  simp only [aa,bb,cc,dd,ee,ff,Fin.mk_le_mk] at h
  have out := h (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have k (x : Nat) (hh : 38 ≤ x) : 38+(x-38)=x := by omega
  simpa only [k a (by omega),k b (by omega),k c (by omega),
    k d (by omega),k e (by omega),k f (by omega)] using out

theorem fiveNeed245 (a b c d e f : Nat)
    (ab:a≤b) (bc:b≤c) (cd:c≤d) (de:d≤e) (ef:e≤f)
    (total:a+b+c+d+e+f=245) : 205≤b+c+d+e+f := by omega

/-- At total demand 205, the smaller side/large side inequalities used for the
    two possible hole splits. These do not assert that any surviving word exists. -/
theorem thresholds (small large : Nat) (need:205≤small+large) :
    ((small≤100 ∧ large≤107) → 98≤small ∧ 105≤large) ∧
    ((small≤102 ∧ large≤104) → 101≤small ∧ 103≤large) := by omega

#print axioms all245
#print axioms fiveNeed245
#print axioms thresholds

end Margin68

