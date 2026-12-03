import Charges70
namespace Arms70
open Charges70
set_option maxRecDepth 15000

-- Five-coordinate positions on two sheets. Axis slots skip the changed bit.
def bit (n : Nat) : EdgeBit := (n,true)
def opposed (v : EdgeBit) : EdgeBit := (v.1,!v.2)
def edge (d x z : Nat) :=
  let i := x % 2^d + x / (2^(d+1)) * 2^d
  bit (1 + 32*d + 2*i + z)
def hole (x : Nat) := bit (161+x)
def join (x j : Nat) := bit (193+4*x+j)
def single (v : EdgeBit) : Event := [[v]]
def pair4 (a b c d : EdgeBit) : Event := [[a,b],[a,c],[a,d],[b,c],[b,d],[c,d]]
def triple4 (a b c d : EdgeBit) : Event := [[a,b,c],[a,b,d],[a,c,d],[b,c,d]]

/-- Each joint budget is checked on actual edge and hole bits. The counting
    events are the successive unit contributions to the slot deficits. -/
def physical (m : Nat) (words : List Nat) : Data := Id.run do
  let mut bad : Array Pattern := #[]
  let sites := List.range 32
  let mut groups : Array (List Event) :=
    #[sites.map (fun x => single (hole x)), sites.map (fun x => single (opposed (hole x)))]
  let mut caps := #[4,28]
  for d in List.range 5 do
    let mut costs := #[]
    let saturated := words[d]! == 20
    for i in List.range 16 do
      let x := i%2^d + i/2^d * 2^(d+1)
      let y := x+2^d
      let a := hole x
      let b := hole y
      let u := edge d x 0
      let v := edge d x 1
      bad := bad.push [u,v,opposed a,opposed b]
      let c := opposed u
      let e := opposed v
      if saturated then
        for pat in pair4 a b c e do bad := bad.push pat
      else
        costs := (costs.push (pair4 a b c e)).push (triple4 a b c e)
        bad := bad.push [a,b,c,e]
      for j in List.range 4 do
        if words[5+5*j+d]!.testBit i then
          bad := bad.push [join x j,join y j,edge d x (j%2)]
      for r in List.range d do
        if !x.testBit r then
          for z in List.range 2 do
            bad := bad.push [edge d x z,edge d (x+2^r) z,edge r x z,edge r y z]
    groups := groups.push costs.toList
    caps := caps.push (20-words[d]!)
  for q in List.range 2 do
    let mut costs := #[]
    for x in sites do
      let u := join x (2*q)
      let v := join x (2*q+1)
      let c := hole x
      let a := opposed u
      let b := opposed v
      if m.testBit (32*q+x) then
        costs := ((costs.push (single a)).push (single b)).push (single c)
      else
        bad := bad.push [u,v,opposed c]
        costs := (costs.push [[a,b],[a,c],[b,c]]).push [[a,b,c]]
    groups := groups.push costs.toList
    caps := caps.push 4
  return ⟨bad,groups,caps⟩

def accepts (p : Holes68.Board) (a : Bits) := admissible (physical p.holes p.goals) a
def wired (p : Holes68.Board) (w : Wire) :=
  semantic (physical p.holes p.goals) w p.full

theorem lifts (p : Holes68.Board) (w : Wire) (h : wired p w = true)
    (a : Bits) (ok : accepts p a) : ∃ v, Holes68.Sat v p.full :=
  ⟨_,toFormula _ _ _ h a ok⟩

#print axioms lifts
end Arms70
