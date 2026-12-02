import SpinTables

namespace Spin401
open SpinFactors
set_option maxRecDepth 60000
set_option maxHeartbeats 5000000

open SpinCompact
private def p172_7 : View := ⟨[0],c7⟩
private def p172_149 : View := ⟨[0,1,2,4],c149⟩
private def p172_171 : View := ⟨[0,1,2,3,4,5,6,7],c171⟩
private def p172_172 : View := ⟨[1,2,3,4,5,6,7],c172⟩
def b172 : List Nat := [74,78,96,101,102,1088,1093,1094]
def t172 : List View := [p172_7,p172_149,p172_171]
private theorem z172_0_128 : Good (check t172 p172_172) 0 128 := fromRun _ _ _ (by decide +kernel)
private theorem z172_128_128 : Good (check t172 p172_172) 128 128 := fromRun _ _ _ (by decide +kernel)
private theorem z172_0_256 : Good (check t172 p172_172) 0 256 := joinRuns _ 0 128 128 z172_0_128 z172_128_128
theorem ok172 (g : Nat → Bool) : score [f007,f149,f171] g ≤ eval f172 g :=
  by
    have h7 := convert b172 f007 p172_7 g (by decide +kernel) (same7 g)
    have h149 := convert b172 f149 p172_149 g (by decide +kernel) (same149 g)
    have h171 := convert b172 f171 p172_171 g (by decide +kernel) (same171 g)
    have h172 := convert b172 f172 p172_172 g (by decide +kernel) (same172 g)
    apply compactUpper b172 _ t172 f172 p172_172 g _ h172 (allRuns _ _ z172_0_256)
    change [eval f007 g,eval f149 g,eval f171 g] = [get p172_7 (word b172 g),get p172_149 (word b172 g),get p172_171 (word b172 g)]
    rw [h7, h149, h171]

private def p173_172 : View := ⟨[0,1,2,3,4,5,6],c172⟩
private def p173_173 : View := ⟨[1,2,3,4,5,6],c173⟩
def b173 : List Nat := [78,96,101,102,1088,1093,1094]
def t173 : List View := [p173_172]
private theorem z173_0_128 : Good (check t173 p173_173) 0 128 := fromRun _ _ _ (by decide +kernel)
theorem ok173 (g : Nat → Bool) : score [f172] g ≤ eval f173 g :=
  by
    have h172 := convert b173 f172 p173_172 g (by decide +kernel) (same172 g)
    have h173 := convert b173 f173 p173_173 g (by decide +kernel) (same173 g)
    apply compactUpper b173 _ t173 f173 p173_173 g _ h173 (allRuns _ _ z173_0_128)
    change [eval f172 g] = [get p173_172 (word b173 g)]
    rw [h172]

private def p174_173 : View := ⟨[0,1,2,3,4,5],c173⟩
private def p174_174 : View := ⟨[1,2,3,4,5],c174⟩
def b174 : List Nat := [96,101,102,1088,1093,1094]
def t174 : List View := [p174_173]
private theorem z174_0_64 : Good (check t174 p174_174) 0 64 := fromRun _ _ _ (by decide +kernel)
theorem ok174 (g : Nat → Bool) : score [f173] g ≤ eval f174 g :=
  by
    have h173 := convert b174 f173 p174_173 g (by decide +kernel) (same173 g)
    have h174 := convert b174 f174 p174_174 g (by decide +kernel) (same174 g)
    apply compactUpper b174 _ t174 f174 p174_174 g _ h174 (allRuns _ _ z174_0_64)
    change [eval f173 g] = [get p174_173 (word b174 g)]
    rw [h173]

private def p175_10 : View := ⟨[0],c10⟩
private def p175_127 : View := ⟨[0,1],c127⟩
private def p175_174 : View := ⟨[0,1,2,3,4],c174⟩
private def p175_175 : View := ⟨[1,2,3,4],c175⟩
def b175 : List Nat := [101,102,1088,1093,1094]
def t175 : List View := [p175_10,p175_127,p175_174]
private theorem z175_0_32 : Good (check t175 p175_175) 0 32 := fromRun _ _ _ (by decide +kernel)
theorem ok175 (g : Nat → Bool) : score [f010,f127,f174] g ≤ eval f175 g :=
  by
    have h10 := convert b175 f010 p175_10 g (by decide +kernel) (same10 g)
    have h127 := convert b175 f127 p175_127 g (by decide +kernel) (same127 g)
    have h174 := convert b175 f174 p175_174 g (by decide +kernel) (same174 g)
    have h175 := convert b175 f175 p175_175 g (by decide +kernel) (same175 g)
    apply compactUpper b175 _ t175 f175 p175_175 g _ h175 (allRuns _ _ z175_0_32)
    change [eval f010 g,eval f127 g,eval f174 g] = [get p175_10 (word b175 g),get p175_127 (word b175 g),get p175_174 (word b175 g)]
    rw [h10, h127, h174]

private def p176_11 : View := ⟨[0],c11⟩
private def p176_175 : View := ⟨[0,1,2,3],c175⟩
private def p176_176 : View := ⟨[1,2,3],c176⟩
def b176 : List Nat := [102,1088,1093,1094]
def t176 : List View := [p176_11,p176_175]
private theorem z176_0_16 : Good (check t176 p176_176) 0 16 := fromRun _ _ _ (by decide +kernel)
theorem ok176 (g : Nat → Bool) : score [f011,f175] g ≤ eval f176 g :=
  by
    have h11 := convert b176 f011 p176_11 g (by decide +kernel) (same11 g)
    have h175 := convert b176 f175 p176_175 g (by decide +kernel) (same175 g)
    have h176 := convert b176 f176 p176_176 g (by decide +kernel) (same176 g)
    apply compactUpper b176 _ t176 f176 p176_176 g _ h176 (allRuns _ _ z176_0_16)
    change [eval f011 g,eval f175 g] = [get p176_11 (word b176 g),get p176_175 (word b176 g)]
    rw [h11, h175]

private def p177_176 : View := ⟨[0,1,2],c176⟩
private def p177_177 : View := ⟨[1,2],c177⟩
def b177 : List Nat := [1088,1093,1094]
def t177 : List View := [p177_176]
private theorem z177_0_8 : Good (check t177 p177_177) 0 8 := fromRun _ _ _ (by decide +kernel)
theorem ok177 (g : Nat → Bool) : score [f176] g ≤ eval f177 g :=
  by
    have h176 := convert b177 f176 p177_176 g (by decide +kernel) (same176 g)
    have h177 := convert b177 f177 p177_177 g (by decide +kernel) (same177 g)
    apply compactUpper b177 _ t177 f177 p177_177 g _ h177 (allRuns _ _ z177_0_8)
    change [eval f176 g] = [get p177_176 (word b177 g)]
    rw [h176]

private def p178_13 : View := ⟨[0],c13⟩
private def p178_139 : View := ⟨[0,1],c139⟩
private def p178_177 : View := ⟨[0,1],c177⟩
private def p178_178 : View := ⟨[1],c178⟩
def b178 : List Nat := [1093,1094]
def t178 : List View := [p178_13,p178_139,p178_177]
private theorem z178_0_4 : Good (check t178 p178_178) 0 4 := fromRun _ _ _ (by decide +kernel)
theorem ok178 (g : Nat → Bool) : score [f013,f139,f177] g ≤ eval f178 g :=
  by
    have h13 := convert b178 f013 p178_13 g (by decide +kernel) (same13 g)
    have h139 := convert b178 f139 p178_139 g (by decide +kernel) (same139 g)
    have h177 := convert b178 f177 p178_177 g (by decide +kernel) (same177 g)
    have h178 := convert b178 f178 p178_178 g (by decide +kernel) (same178 g)
    apply compactUpper b178 _ t178 f178 p178_178 g _ h178 (allRuns _ _ z178_0_4)
    change [eval f013 g,eval f139 g,eval f177 g] = [get p178_13 (word b178 g),get p178_139 (word b178 g),get p178_177 (word b178 g)]
    rw [h13, h139, h177]

private def p179_14 : View := ⟨[0],c14⟩
private def p179_178 : View := ⟨[0],c178⟩
private def p179_179 : View := ⟨[],c179⟩
def b179 : List Nat := [1094]
def t179 : List View := [p179_14,p179_178]
private theorem z179_0_2 : Good (check t179 p179_179) 0 2 := fromRun _ _ _ (by decide +kernel)
theorem ok179 (g : Nat → Bool) : score [f014,f178] g ≤ eval f179 g :=
  by
    have h14 := convert b179 f014 p179_14 g (by decide +kernel) (same14 g)
    have h178 := convert b179 f178 p179_178 g (by decide +kernel) (same178 g)
    have h179 := convert b179 f179 p179_179 g (by decide +kernel) (same179 g)
    apply compactUpper b179 _ t179 f179 p179_179 g _ h179 (allRuns _ _ z179_0_2)
    change [eval f014 g,eval f178 g] = [get p179_14 (word b179 g),get p179_178 (word b179 g)]
    rw [h14, h178]

end Spin401
