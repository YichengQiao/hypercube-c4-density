import Five87
namespace Even87
open Core75 Degree75 Fold75 Shared78 Project80 Columns79 Budget81 Defect80 Parity81 Threshold81
open Shore81
def radius (g:Graph)(i:Axis)(s:Bool)(r:Nat):=
 (∃R,Copy81.fixed R i s ∧ edits g R i s=r) ∧
 (∀R,Copy81.fixed R i s→r≤edits g R i s)
theorem trim (g H:Graph)(i:Axis)(s:Bool)(r:Nat)
    (z:radius g i s r)(h:Star81.nearest g H)(a:distance g H=15):
 r≤15 ∧ (r=0→15≤value g i) ∧ (r=2→11≤value g i) ∧
 (value g i≤9→3≤r):=by
  obtain ⟨⟨R,t,u⟩,m⟩:=z
  have x:=floor g R H i s h t
  have k:Copy81.fixed H i s:=fun x hx _ a b ne _ _=>h.1 x hx a b ne
  have y:=m H k
  have q:=Shore81.split g H i
  cases s <;> omega
theorem extremal (g H:Graph)(i:Axis)(s:Bool)
   (h:Star81.preferred g H i)(a:distance g H=15)(v:value g i=7)
   (z:radius g i s 4):colCost g H i=0:=by
  obtain ⟨R,t,u⟩:=z.1
  by_cases p:colCost g H i=0
  · exact p
  have y:=strict g R H i s h (by omega) t
  omega
#print axioms trim
#print axioms extremal
end Even87
