import Core75
namespace Ring88
open Core75
set_option maxHeartbeats 40000000
set_option maxRecDepth 100000
abbrev J:=Fin 4
abbrev K:=Fin 3
def rows:=List.finRange 4
def ts:=List.finRange 3
def loc (j:J):=2^(j.val+1)
def arm (j:J):=8*loc j
def exterior (t:K)(q:K):=
  if q.val=0 then 8*2^(5+t.val) else if q.val=1 then 5+t.val else 13+t.val
def path (j:J)(t q:K):=arm j+exterior t q
def high (e:Nat):=e/8+2^(e%8)
def co (e f:Nat):Bool:=
  let x:=e/8; let y:=f/8
  if e%8=f%8 then
    let a:=x ^^^ y
    a != 0 && ((a &&& (a-1))==0)
  else x==y || x==high f || high e==y || high e==high f
def shot (e:Nat)(j:J)(t:K):Bool:=co e (path j t 0)||co e (path j t 1)||co e (path j t 2)
def local₀ (e:Nat):Bool:=
  (e==0) || (1≤e && e≤4) || (9≤e && e≤12) || rows.any (fun j=>arm j==e)
def center (e:Nat):Bool:=ts.any (fun t=>ts.any (fun q=>exterior t q==e))
def valid (e:Nat):Bool:= !((e/8).testBit (e%8)) && !local₀ e
def gap (b:Bool)(x:Nat):= ((x==2)||(x==(if b then 5 else 3))).toNat
def need (b:Bool)(e:Nat):=3-gap b (e/8)-gap b (high e)
def stock (b:Bool)(j:J):=need b (arm j)-1
def cap (b:Bool)(e:Nat):= (co e 0).toNat+total rows
  (fun j=>min (stock b j) (total ts (fun t=>(shot e j t).toNat)))
theorem cells:∀j:J,∀t q:K,∀r s:K,
  co (exterior r s) (path j t q)=true→exterior r s=exterior t q:=by decide +kernel
theorem stockSum:∀b:Bool,total rows (stock b)=6:=by decide +kernel
theorem exteriorNeed:∀b:Bool,∀r s:K,need b (exterior r s)=3:=by decide +kernel
theorem plan:∀e:Fin 2048,valid e.val=true→center e.val=false→
   ∀b:Bool,cap b e.val<need b e.val:=by decide +kernel
#print axioms plan
#print axioms cells
end Ring88
