import Std

namespace PairEdit77
set_option maxHeartbeats 300000

-- Common edit counts sorted in decreasing order. The minority size is l.
structure Stitch (L tau minority : Nat) where
  x : Nat
  y : Nat
  l : Nat
  disc : Nat
  ordinary : Nat
  pairDefects : Nat
  ordered : y ≤ x
  lower : minority ≤ y
  common : disc ≤ x+y
  limit : x+y ≤ L
  cut : disc≤26 → l=0 ∨ 2*l+4≤disc
  oddSix : ordinary ≤ 528+y
  plane : 683+pairDefects ≤ ordinary+192
  uniform : (64+x+y ≤ pairDefects+L+l) ∨ (tau+x ≤ L+l)

theorem six (m w q : Nat) (occ : 5*m=240+2*w) (degree : q+3*m=400) :
    m≤132 := by omega

theorem numeric (L tau minority : Nat) (a : Stitch L tau minority) :
    min 27 (tau+min 2 minority) ≤ L := by
  obtain ⟨x,y,l,disc,o,d,ord,m,c,t,cut,os,p,u⟩:=a
  by_cases small:L≤26
  · rcases cut (by omega) with h|h <;> omega
  · omega

theorem pair (L tau minority : Nat) (a : Stitch L tau minority) (prior : 15≤tau) :
    15+min 2 minority ≤ L := by
  have h:=numeric L tau minority a
  omega

theorem sameParity (L tau minority nOdd : Nat) (a : Stitch L tau minority) (prior : 15≤tau)
    (odd : nOdd%2=1) (count : nOdd≤6) (m : minority=min nOdd (6-nOdd)) :
    16≤L := by
  have h:=pair L tau minority a prior
  omega

theorem lightA (L tau : Nat) (a : Stitch L tau 1) (prior : 15≤tau) : 16≤L :=
  pair _ _ _ a prior

theorem equality (L tau minority : Nat) (a : Stitch L tau minority) (prior : 15≤tau)
    (v : L=15) : a.x=0 ∧ a.y=0 ∧ a.l=0 ∧ tau=15 := by
  have ord:=a.ordered
  have c:=a.common
  have t:=a.limit
  have os:=a.oddSix
  have p:=a.plane
  have u:=a.uniform
  rcases a.cut (by omega) with h|h <;> omega

#print axioms numeric
#print axioms sameParity
#print axioms lightA
#print axioms equality
end PairEdit77
