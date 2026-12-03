import L81SpinTables

namespace Spin491
open SpinFactors
set_option maxRecDepth 60000
set_option maxHeartbeats 5000000

open SpinCompact
private def p107_106 : View := ⟨[1,2,0],c106⟩
private def p107_107 : View := ⟨[1,2],c107⟩
def b107 : List Nat := [1284,260,263]
def t107 : List View := [p107_106]
private theorem z107_0_8 : Good (check t107 p107_107) 0 8 := fromRun _ _ _ (by decide +kernel)
theorem ok107 (g : Nat → Bool) : score [f106] g ≤ eval f107 g :=
  by
    have h106 := convert b107 f106 p107_106 g (by decide +kernel) (same106 g)
    have h107 := convert b107 f107 p107_107 g (by decide +kernel) (same107 g)
    apply compactUpper b107 _ t107 f107 p107_107 g _ h107 (allRuns _ _ z107_0_8)
    change [eval f106 g] = [get p107_106 (word b107 g)]
    rw [h106]

private def p108_65 : View := ⟨[0,3],c65⟩
private def p108_66 : View := ⟨[1,2,0,3],c66⟩
private def p108_108 : View := ⟨[1,2,3],c108⟩
def b108 : List Nat := [454,324,326,836]
def t108 : List View := [p108_65,p108_66]
private theorem z108_0_16 : Good (check t108 p108_108) 0 16 := fromRun _ _ _ (by decide +kernel)
theorem ok108 (g : Nat → Bool) : score [f065,f066] g ≤ eval f108 g :=
  by
    have h65 := convert b108 f065 p108_65 g (by decide +kernel) (same65 g)
    have h66 := convert b108 f066 p108_66 g (by decide +kernel) (same66 g)
    have h108 := convert b108 f108 p108_108 g (by decide +kernel) (same108 g)
    apply compactUpper b108 _ t108 f108 p108_108 g _ h108 (allRuns _ _ z108_0_16)
    change [eval f065 g,eval f066 g] = [get p108_65 (word b108 g),get p108_66 (word b108 g)]
    rw [h65, h66]

private def p109_39 : View := ⟨[1,2,3,0],c39⟩
private def p109_40 : View := ⟨[1,2,3,0],c40⟩
private def p109_109 : View := ⟨[1,2,3],c109⟩
def b109 : List Nat := [768,256,262,270]
def t109 : List View := [p109_39,p109_40]
private theorem z109_0_16 : Good (check t109 p109_109) 0 16 := fromRun _ _ _ (by decide +kernel)
theorem ok109 (g : Nat → Bool) : score [f039,f040] g ≤ eval f109 g :=
  by
    have h39 := convert b109 f039 p109_39 g (by decide +kernel) (same39 g)
    have h40 := convert b109 f040 p109_40 g (by decide +kernel) (same40 g)
    have h109 := convert b109 f109 p109_109 g (by decide +kernel) (same109 g)
    apply compactUpper b109 _ t109 f109 p109_109 g _ h109 (allRuns _ _ z109_0_16)
    change [eval f039 g,eval f040 g] = [get p109_39 (word b109 g),get p109_40 (word b109 g)]
    rw [h39, h40]

private def p110_55 : View := ⟨[2,0],c55⟩
private def p110_56 : View := ⟨[1,2,3,0],c56⟩
private def p110_110 : View := ⟨[1,2,3],c110⟩
def b110 : List Nat := [779,267,270,334]
def t110 : List View := [p110_55,p110_56]
private theorem z110_0_16 : Good (check t110 p110_110) 0 16 := fromRun _ _ _ (by decide +kernel)
theorem ok110 (g : Nat → Bool) : score [f055,f056] g ≤ eval f110 g :=
  by
    have h55 := convert b110 f055 p110_55 g (by decide +kernel) (same55 g)
    have h56 := convert b110 f056 p110_56 g (by decide +kernel) (same56 g)
    have h110 := convert b110 f110 p110_110 g (by decide +kernel) (same110 g)
    apply compactUpper b110 _ t110 f110 p110_110 g _ h110 (allRuns _ _ z110_0_16)
    change [eval f055 g,eval f056 g] = [get p110_55 (word b110 g),get p110_56 (word b110 g)]
    rw [h55, h56]

private def p111_71 : View := ⟨[0,3],c71⟩
private def p111_72 : View := ⟨[1,2,0,3],c72⟩
private def p111_111 : View := ⟨[1,2,3],c111⟩
def b111 : List Nat := [850,833,834,865]
def t111 : List View := [p111_71,p111_72]
private theorem z111_0_16 : Good (check t111 p111_111) 0 16 := fromRun _ _ _ (by decide +kernel)
theorem ok111 (g : Nat → Bool) : score [f071,f072] g ≤ eval f111 g :=
  by
    have h71 := convert b111 f071 p111_71 g (by decide +kernel) (same71 g)
    have h72 := convert b111 f072 p111_72 g (by decide +kernel) (same72 g)
    have h111 := convert b111 f111 p111_111 g (by decide +kernel) (same111 g)
    apply compactUpper b111 _ t111 f111 p111_111 g _ h111 (allRuns _ _ z111_0_16)
    change [eval f071 g,eval f072 g] = [get p111_71 (word b111 g),get p111_72 (word b111 g)]
    rw [h71, h72]

private def p112_111 : View := ⟨[1,2,0],c111⟩
private def p112_112 : View := ⟨[1,2],c112⟩
def b112 : List Nat := [865,833,834]
def t112 : List View := [p112_111]
private theorem z112_0_8 : Good (check t112 p112_112) 0 8 := fromRun _ _ _ (by decide +kernel)
theorem ok112 (g : Nat → Bool) : score [f111] g ≤ eval f112 g :=
  by
    have h111 := convert b112 f111 p112_111 g (by decide +kernel) (same111 g)
    have h112 := convert b112 f112 p112_112 g (by decide +kernel) (same112 g)
    apply compactUpper b112 _ t112 f112 p112_112 g _ h112 (allRuns _ _ z112_0_8)
    change [eval f111 g] = [get p112_111 (word b112 g)]
    rw [h111]

private def p113_73 : View := ⟨[0,3],c73⟩
private def p113_74 : View := ⟨[1,2,0,3],c74⟩
private def p113_113 : View := ⟨[1,2,3],c113⟩
def b113 : List Nat := [855,833,839,1857]
def t113 : List View := [p113_73,p113_74]
private theorem z113_0_16 : Good (check t113 p113_113) 0 16 := fromRun _ _ _ (by decide +kernel)
theorem ok113 (g : Nat → Bool) : score [f073,f074] g ≤ eval f113 g :=
  by
    have h73 := convert b113 f073 p113_73 g (by decide +kernel) (same73 g)
    have h74 := convert b113 f074 p113_74 g (by decide +kernel) (same74 g)
    have h113 := convert b113 f113 p113_113 g (by decide +kernel) (same113 g)
    apply compactUpper b113 _ t113 f113 p113_113 g _ h113 (allRuns _ _ z113_0_16)
    change [eval f073 g,eval f074 g] = [get p113_73 (word b113 g),get p113_74 (word b113 g)]
    rw [h73, h74]

private def p114_113 : View := ⟨[1,2,0],c113⟩
private def p114_114 : View := ⟨[1,2],c114⟩
def b114 : List Nat := [1857,833,839]
def t114 : List View := [p114_113]
private theorem z114_0_8 : Good (check t114 p114_114) 0 8 := fromRun _ _ _ (by decide +kernel)
theorem ok114 (g : Nat → Bool) : score [f113] g ≤ eval f114 g :=
  by
    have h113 := convert b114 f113 p114_113 g (by decide +kernel) (same113 g)
    have h114 := convert b114 f114 p114_114 g (by decide +kernel) (same114 g)
    apply compactUpper b114 _ t114 f114 p114_114 g _ h114 (allRuns _ _ z114_0_8)
    change [eval f113 g] = [get p114_113 (word b114 g)]
    rw [h113]

end Spin491
