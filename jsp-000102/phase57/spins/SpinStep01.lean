import SpinTables

namespace Spin401
open SpinFactors
set_option maxRecDepth 60000
set_option maxHeartbeats 5000000

open SpinCompact
private def p107_28 : View := ⟨[1,0,3],c28⟩
private def p107_29 : View := ⟨[1,2,0,3],c29⟩
private def p107_107 : View := ⟨[1,2,3],c107⟩
def b107 : List Nat := [51,33,35,97]
def t107 : List View := [p107_28,p107_29]
private theorem z107_0_16 : Good (check t107 p107_107) 0 16 := fromRun _ _ _ (by decide +kernel)
theorem ok107 (g : Nat → Bool) : score [f028,f029] g ≤ eval f107 g :=
  by
    have h28 := convert b107 f028 p107_28 g (by decide +kernel) (same28 g)
    have h29 := convert b107 f029 p107_29 g (by decide +kernel) (same29 g)
    have h107 := convert b107 f107 p107_107 g (by decide +kernel) (same107 g)
    apply compactUpper b107 _ t107 f107 p107_107 g _ h107 (allRuns _ _ z107_0_16)
    change [eval f028 g,eval f029 g] = [get p107_28 (word b107 g),get p107_29 (word b107 g)]
    rw [h28, h29]

private def p108_42 : View := ⟨[0,3],c42⟩
private def p108_43 : View := ⟨[1,2,0,3],c43⟩
private def p108_108 : View := ⟨[1,2,3],c108⟩
def b108 : List Nat := [82,65,66,97]
def t108 : List View := [p108_42,p108_43]
private theorem z108_0_16 : Good (check t108 p108_108) 0 16 := fromRun _ _ _ (by decide +kernel)
theorem ok108 (g : Nat → Bool) : score [f042,f043] g ≤ eval f108 g :=
  by
    have h42 := convert b108 f042 p108_42 g (by decide +kernel) (same42 g)
    have h43 := convert b108 f043 p108_43 g (by decide +kernel) (same43 g)
    have h108 := convert b108 f108 p108_108 g (by decide +kernel) (same108 g)
    apply compactUpper b108 _ t108 f108 p108_108 g _ h108 (allRuns _ _ z108_0_16)
    change [eval f042 g,eval f043 g] = [get p108_42 (word b108 g),get p108_43 (word b108 g)]
    rw [h42, h43]

private def p109_44 : View := ⟨[0,3],c44⟩
private def p109_45 : View := ⟨[1,2,0,3],c45⟩
private def p109_109 : View := ⟨[1,2,3],c109⟩
def b109 : List Nat := [84,65,68,193]
def t109 : List View := [p109_44,p109_45]
private theorem z109_0_16 : Good (check t109 p109_109) 0 16 := fromRun _ _ _ (by decide +kernel)
theorem ok109 (g : Nat → Bool) : score [f044,f045] g ≤ eval f109 g :=
  by
    have h44 := convert b109 f044 p109_44 g (by decide +kernel) (same44 g)
    have h45 := convert b109 f045 p109_45 g (by decide +kernel) (same45 g)
    have h109 := convert b109 f109 p109_109 g (by decide +kernel) (same109 g)
    apply compactUpper b109 _ t109 f109 p109_109 g _ h109 (allRuns _ _ z109_0_16)
    change [eval f044 g,eval f045 g] = [get p109_44 (word b109 g),get p109_45 (word b109 g)]
    rw [h44, h45]

private def p110_109 : View := ⟨[1,2,0],c109⟩
private def p110_110 : View := ⟨[1,2],c110⟩
def b110 : List Nat := [193,65,68]
def t110 : List View := [p110_109]
private theorem z110_0_8 : Good (check t110 p110_110) 0 8 := fromRun _ _ _ (by decide +kernel)
theorem ok110 (g : Nat → Bool) : score [f109] g ≤ eval f110 g :=
  by
    have h109 := convert b110 f109 p110_109 g (by decide +kernel) (same109 g)
    have h110 := convert b110 f110 p110_110 g (by decide +kernel) (same110 g)
    apply compactUpper b110 _ t110 f110 p110_110 g _ h110 (allRuns _ _ z110_0_8)
    change [eval f109 g] = [get p110_109 (word b110 g)]
    rw [h109]

private def p111_46 : View := ⟨[0,3],c46⟩
private def p111_47 : View := ⟨[1,2,0,3],c47⟩
private def p111_111 : View := ⟨[1,2,3],c111⟩
def b111 : List Nat := [87,65,71,1089]
def t111 : List View := [p111_46,p111_47]
private theorem z111_0_16 : Good (check t111 p111_111) 0 16 := fromRun _ _ _ (by decide +kernel)
theorem ok111 (g : Nat → Bool) : score [f046,f047] g ≤ eval f111 g :=
  by
    have h46 := convert b111 f046 p111_46 g (by decide +kernel) (same46 g)
    have h47 := convert b111 f047 p111_47 g (by decide +kernel) (same47 g)
    have h111 := convert b111 f111 p111_111 g (by decide +kernel) (same111 g)
    apply compactUpper b111 _ t111 f111 p111_111 g _ h111 (allRuns _ _ z111_0_16)
    change [eval f046 g,eval f047 g] = [get p111_46 (word b111 g),get p111_47 (word b111 g)]
    rw [h46, h47]

private def p112_62 : View := ⟨[0,3],c62⟩
private def p112_63 : View := ⟨[1,2,0,3],c63⟩
private def p112_112 : View := ⟨[1,2,3],c112⟩
def b112 : List Nat := [108,74,76,202]
def t112 : List View := [p112_62,p112_63]
private theorem z112_0_16 : Good (check t112 p112_112) 0 16 := fromRun _ _ _ (by decide +kernel)
theorem ok112 (g : Nat → Bool) : score [f062,f063] g ≤ eval f112 g :=
  by
    have h62 := convert b112 f062 p112_62 g (by decide +kernel) (same62 g)
    have h63 := convert b112 f063 p112_63 g (by decide +kernel) (same63 g)
    have h112 := convert b112 f112 p112_112 g (by decide +kernel) (same112 g)
    apply compactUpper b112 _ t112 f112 p112_112 g _ h112 (allRuns _ _ z112_0_16)
    change [eval f062 g,eval f063 g] = [get p112_62 (word b112 g),get p112_63 (word b112 g)]
    rw [h62, h63]

private def p113_112 : View := ⟨[1,2,0],c112⟩
private def p113_113 : View := ⟨[1,2],c113⟩
def b113 : List Nat := [202,74,76]
def t113 : List View := [p113_112]
private theorem z113_0_8 : Good (check t113 p113_113) 0 8 := fromRun _ _ _ (by decide +kernel)
theorem ok113 (g : Nat → Bool) : score [f112] g ≤ eval f113 g :=
  by
    have h112 := convert b113 f112 p113_112 g (by decide +kernel) (same112 g)
    have h113 := convert b113 f113 p113_113 g (by decide +kernel) (same113 g)
    apply compactUpper b113 _ t113 f113 p113_113 g _ h113 (allRuns _ _ z113_0_8)
    change [eval f112 g] = [get p113_112 (word b113 g)]
    rw [h112]

private def p114_68 : View := ⟨[0,3],c68⟩
private def p114_69 : View := ⟨[1,2,0,3],c69⟩
private def p114_114 : View := ⟨[1,2,3],c114⟩
def b114 : List Nat := [111,74,79,1098]
def t114 : List View := [p114_68,p114_69]
private theorem z114_0_16 : Good (check t114 p114_114) 0 16 := fromRun _ _ _ (by decide +kernel)
theorem ok114 (g : Nat → Bool) : score [f068,f069] g ≤ eval f114 g :=
  by
    have h68 := convert b114 f068 p114_68 g (by decide +kernel) (same68 g)
    have h69 := convert b114 f069 p114_69 g (by decide +kernel) (same69 g)
    have h114 := convert b114 f114 p114_114 g (by decide +kernel) (same114 g)
    apply compactUpper b114 _ t114 f114 p114_114 g _ h114 (allRuns _ _ z114_0_16)
    change [eval f068 g,eval f069 g] = [get p114_68 (word b114 g),get p114_69 (word b114 g)]
    rw [h68, h69]

end Spin401
