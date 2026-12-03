import L81SpinTables

namespace Spin491
open SpinFactors
set_option maxRecDepth 60000
set_option maxHeartbeats 5000000

open SpinCompact
private def p83_57 : View := ⟨[0,1],c57⟩
private def p83_83 : View := ⟨[1],c83⟩
def b83 : List Nat := [335,1291]
def t83 : List View := [p83_57]
private theorem z83_0_4 : Good (check t83 p83_83) 0 4 := fromRun _ _ _ (by decide +kernel)
theorem ok83 (g : Nat → Bool) : score [f057] g ≤ eval f083 g :=
  by
    have h57 := convert b83 f057 p83_57 g (by decide +kernel) (same57 g)
    have h83 := convert b83 f083 p83_83 g (by decide +kernel) (same83 g)
    apply compactUpper b83 _ t83 f083 p83_83 g _ h83 (allRuns _ _ z83_0_4)
    change [eval f057 g] = [get p83_57 (word b83 g)]
    rw [h57]

private def p84_15 : View := ⟨[0,3],c15⟩
private def p84_16 : View := ⟨[0,1,2,3],c16⟩
private def p84_84 : View := ⟨[1,2,3],c84⟩
def b84 : List Nat := [0,5,13,256]
def t84 : List View := [p84_15,p84_16]
private theorem z84_0_16 : Good (check t84 p84_84) 0 16 := fromRun _ _ _ (by decide +kernel)
theorem ok84 (g : Nat → Bool) : score [f015,f016] g ≤ eval f084 g :=
  by
    have h15 := convert b84 f015 p84_15 g (by decide +kernel) (same15 g)
    have h16 := convert b84 f016 p84_16 g (by decide +kernel) (same16 g)
    have h84 := convert b84 f084 p84_84 g (by decide +kernel) (same84 g)
    apply compactUpper b84 _ t84 f084 p84_84 g _ h84 (allRuns _ _ z84_0_16)
    change [eval f015 g,eval f016 g] = [get p84_15 (word b84 g),get p84_16 (word b84 g)]
    rw [h15, h16]

private def p85_17 : View := ⟨[0,3],c17⟩
private def p85_18 : View := ⟨[0,3],c18⟩
private def p85_19 : View := ⟨[0,1,2,3],c19⟩
private def p85_85 : View := ⟨[1,2,3],c85⟩
def b85 : List Nat := [3,5,69,259]
def t85 : List View := [p85_17,p85_18,p85_19]
private theorem z85_0_16 : Good (check t85 p85_85) 0 16 := fromRun _ _ _ (by decide +kernel)
theorem ok85 (g : Nat → Bool) : score [f017,f018,f019] g ≤ eval f085 g :=
  by
    have h17 := convert b85 f017 p85_17 g (by decide +kernel) (same17 g)
    have h18 := convert b85 f018 p85_18 g (by decide +kernel) (same18 g)
    have h19 := convert b85 f019 p85_19 g (by decide +kernel) (same19 g)
    have h85 := convert b85 f085 p85_85 g (by decide +kernel) (same85 g)
    apply compactUpper b85 _ t85 f085 p85_85 g _ h85 (allRuns _ _ z85_0_16)
    change [eval f017 g,eval f018 g,eval f019 g] = [get p85_17 (word b85 g),get p85_18 (word b85 g),get p85_19 (word b85 g)]
    rw [h17, h18, h19]

private def p86_20 : View := ⟨[0,2],c20⟩
private def p86_21 : View := ⟨[0,1,2,3],c21⟩
private def p86_86 : View := ⟨[1,2,3],c86⟩
def b86 : List Nat := [4,5,133,260]
def t86 : List View := [p86_20,p86_21]
private theorem z86_0_16 : Good (check t86 p86_86) 0 16 := fromRun _ _ _ (by decide +kernel)
theorem ok86 (g : Nat → Bool) : score [f020,f021] g ≤ eval f086 g :=
  by
    have h20 := convert b86 f020 p86_20 g (by decide +kernel) (same20 g)
    have h21 := convert b86 f021 p86_21 g (by decide +kernel) (same21 g)
    have h86 := convert b86 f086 p86_86 g (by decide +kernel) (same86 g)
    apply compactUpper b86 _ t86 f086 p86_86 g _ h86 (allRuns _ _ z86_0_16)
    change [eval f020 g,eval f021 g] = [get p86_20 (word b86 g),get p86_21 (word b86 g)]
    rw [h20, h21]

private def p87_86 : View := ⟨[1,0,2],c86⟩
private def p87_87 : View := ⟨[1,2],c87⟩
def b87 : List Nat := [133,5,260]
def t87 : List View := [p87_86]
private theorem z87_0_8 : Good (check t87 p87_87) 0 8 := fromRun _ _ _ (by decide +kernel)
theorem ok87 (g : Nat → Bool) : score [f086] g ≤ eval f087 g :=
  by
    have h86 := convert b87 f086 p87_86 g (by decide +kernel) (same86 g)
    have h87 := convert b87 f087 p87_87 g (by decide +kernel) (same87 g)
    apply compactUpper b87 _ t87 f087 p87_87 g _ h87 (allRuns _ _ z87_0_8)
    change [eval f086 g] = [get p87_86 (word b87 g)]
    rw [h86]

private def p88_22 : View := ⟨[0,3],c22⟩
private def p88_23 : View := ⟨[1,0,2,3],c23⟩
private def p88_88 : View := ⟨[1,2,3],c88⟩
def b88 : List Nat := [6,5,262,517]
def t88 : List View := [p88_22,p88_23]
private theorem z88_0_16 : Good (check t88 p88_88) 0 16 := fromRun _ _ _ (by decide +kernel)
theorem ok88 (g : Nat → Bool) : score [f022,f023] g ≤ eval f088 g :=
  by
    have h22 := convert b88 f022 p88_22 g (by decide +kernel) (same22 g)
    have h23 := convert b88 f023 p88_23 g (by decide +kernel) (same23 g)
    have h88 := convert b88 f088 p88_88 g (by decide +kernel) (same88 g)
    apply compactUpper b88 _ t88 f088 p88_88 g _ h88 (allRuns _ _ z88_0_16)
    change [eval f022 g,eval f023 g] = [get p88_22 (word b88 g),get p88_23 (word b88 g)]
    rw [h22, h23]

private def p89_88 : View := ⟨[1,2,0],c88⟩
private def p89_89 : View := ⟨[1,2],c89⟩
def b89 : List Nat := [517,5,262]
def t89 : List View := [p89_88]
private theorem z89_0_8 : Good (check t89 p89_89) 0 8 := fromRun _ _ _ (by decide +kernel)
theorem ok89 (g : Nat → Bool) : score [f088] g ≤ eval f089 g :=
  by
    have h88 := convert b89 f088 p89_88 g (by decide +kernel) (same88 g)
    have h89 := convert b89 f089 p89_89 g (by decide +kernel) (same89 g)
    apply compactUpper b89 _ t89 f089 p89_89 g _ h89 (allRuns _ _ z89_0_8)
    change [eval f088 g] = [get p89_88 (word b89 g)]
    rw [h88]

private def p90_24 : View := ⟨[0,3],c24⟩
private def p90_25 : View := ⟨[1,0,2,3],c25⟩
private def p90_90 : View := ⟨[1,2,3],c90⟩
def b90 : List Nat := [7,5,263,1029]
def t90 : List View := [p90_24,p90_25]
private theorem z90_0_16 : Good (check t90 p90_90) 0 16 := fromRun _ _ _ (by decide +kernel)
theorem ok90 (g : Nat → Bool) : score [f024,f025] g ≤ eval f090 g :=
  by
    have h24 := convert b90 f024 p90_24 g (by decide +kernel) (same24 g)
    have h25 := convert b90 f025 p90_25 g (by decide +kernel) (same25 g)
    have h90 := convert b90 f090 p90_90 g (by decide +kernel) (same90 g)
    apply compactUpper b90 _ t90 f090 p90_90 g _ h90 (allRuns _ _ z90_0_16)
    change [eval f024 g,eval f025 g] = [get p90_24 (word b90 g),get p90_25 (word b90 g)]
    rw [h24, h25]

end Spin491
