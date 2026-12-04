import Ledger80
import Bound75
namespace Unit91
open Core75 Fold75 Bound75 Ledger80
def data:List (List Nat):=
  [[5,13,21,29,37,45,53,61,69,77,85,93,101,117,133,141,157],
   [5,13,21,29,37,45,53,61,69,77,85,93,101,133,141,149,157],
   [5,13,21,29,37,45,53,61,69,77,85,93,133,141,165,173,197],
   [5,13,21,29,37,45,53,61,69,77,85,101,109,133,141,149,157],
   [5,13,21,29,37,45,53,61,69,77,101,133,141,149,157,181,189],
   [5,13,21,29,37,45,53,61,69,141,149,157,165,173,181,189,197]]
def word (q:List Nat):Graph:=fun e=>q.contains e
theorem valid:data.length=6 ∧ data.all (fun l=>l.all (fun e=>e%8==5))=true:=by decide +kernel
theorem lastSix (g:Graph)(q:List Nat)(hq:q∈data)(f:free g)(p:represents g (word q)):
    edgeCount g≤682:=by
  have a:=List.all_eq_true.mp valid.2 q hq
  have no(x:Nat)(i:Axis)(ne:i≠5):on (word q) x i=false:=by
    by_cases h:addr x i∈q
    · have w:=List.all_eq_true.mp a (addr x i) h
      have t:i.val≠5:=fun z=>ne (Fin.ext z)
      have l:=i.isLt
      simp only [beq_iff_eq,addr]at w
      omega
    simp [on,word,h]
  apply twoOdd g f 5
  intro x hx i j n b c
  have w:=p x (List.mem_range.mpr hx) i j n
  simpa [shape,no _ i b,no _ j c,even]using w
#print axioms lastSix
end Unit91
