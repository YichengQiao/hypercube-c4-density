import Shore81
namespace Cross91
open Core75 Fold75 Shared78 Degree75 Project80 Columns79 Budget81 Defect80 Copy81
theorem bound (g K R:Graph)(i:Axis)(s:Bool)
    (k:Star81.nearest g K)(t:15≤distance g K)
    (a:fixed R i s)(h:Shore81.edits g R i s≤4):
    7≤Parity81.value g i ∧
    (Shore81.edits g R i s≤2→11≤Parity81.value g i) ∧
    (Shore81.edits g R i s=0→15≤Parity81.value g i):=by
  have l:=Shore81.floor g R K i s k a
  omega
#print axioms bound
end Cross91
