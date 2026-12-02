import EnvelopeCase00
import EnvelopeCase01
import EnvelopeCase02
import EnvelopeCase03
import EnvelopeCase04
import EnvelopeCase05
import EnvelopeCase06
import EnvelopeCase07
import EnvelopeCase08
import EnvelopeCase09
import EnvelopeCase10
import EnvelopeCase11
import EnvelopeCase12
import EnvelopeCase13
import EnvelopeCase14
import EnvelopeCase15
import EnvelopeCase16
import EnvelopeCase17
import EnvelopeCase18
import EnvelopeCase19
import EnvelopeCase20
import EnvelopeCase21
import EnvelopeCase22
import EnvelopeCase23

namespace FourEdits62

def charts : List (List Farkas62.Row × List Farkas62.Group) := [
  (EnvelopeCase00.rows,EnvelopeCase00.groups),
  (EnvelopeCase01.rows,EnvelopeCase01.groups),
  (EnvelopeCase02.rows,EnvelopeCase02.groups),
  (EnvelopeCase03.rows,EnvelopeCase03.groups),
  (EnvelopeCase04.rows,EnvelopeCase04.groups),
  (EnvelopeCase05.rows,EnvelopeCase05.groups),
  (EnvelopeCase06.rows,EnvelopeCase06.groups),
  (EnvelopeCase07.rows,EnvelopeCase07.groups),
  (EnvelopeCase08.rows,EnvelopeCase08.groups),
  (EnvelopeCase09.rows,EnvelopeCase09.groups),
  (EnvelopeCase10.rows,EnvelopeCase10.groups),
  (EnvelopeCase11.rows,EnvelopeCase11.groups),
  (EnvelopeCase12.rows,EnvelopeCase12.groups),
  (EnvelopeCase13.rows,EnvelopeCase13.groups),
  (EnvelopeCase14.rows,EnvelopeCase14.groups),
  (EnvelopeCase15.rows,EnvelopeCase15.groups),
  (EnvelopeCase16.rows,EnvelopeCase16.groups),
  (EnvelopeCase17.rows,EnvelopeCase17.groups),
  (EnvelopeCase18.rows,EnvelopeCase18.groups),
  (EnvelopeCase19.rows,EnvelopeCase19.groups),
  (EnvelopeCase20.rows,EnvelopeCase20.groups),
  (EnvelopeCase21.rows,EnvelopeCase21.groups),
  (EnvelopeCase22.rows,EnvelopeCase22.groups),
  (EnvelopeCase23.rows,EnvelopeCase23.groups)]

/-- The 24 checked systems, including the eight shared-horizontal-slot charts. -/
theorem all_infeasible (p : List Farkas62.Row × List Farkas62.Group) (hp : p∈charts) (x : Nat→Int) :
    ¬ Farkas62.Feasible p.1 p.2 x := by
  simp only [charts,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  · subst p; exact EnvelopeCase00.impossible x
  · subst p; exact EnvelopeCase01.impossible x
  · subst p; exact EnvelopeCase02.impossible x
  · subst p; exact EnvelopeCase03.impossible x
  · subst p; exact EnvelopeCase04.impossible x
  · subst p; exact EnvelopeCase05.impossible x
  · subst p; exact EnvelopeCase06.impossible x
  · subst p; exact EnvelopeCase07.impossible x
  · subst p; exact EnvelopeCase08.impossible x
  · subst p; exact EnvelopeCase09.impossible x
  · subst p; exact EnvelopeCase10.impossible x
  · subst p; exact EnvelopeCase11.impossible x
  · subst p; exact EnvelopeCase12.impossible x
  · subst p; exact EnvelopeCase13.impossible x
  · subst p; exact EnvelopeCase14.impossible x
  · subst p; exact EnvelopeCase15.impossible x
  · subst p; exact EnvelopeCase16.impossible x
  · subst p; exact EnvelopeCase17.impossible x
  · subst p; exact EnvelopeCase18.impossible x
  · subst p; exact EnvelopeCase19.impossible x
  · subst p; exact EnvelopeCase20.impossible x
  · subst p; exact EnvelopeCase21.impossible x
  · subst p; exact EnvelopeCase22.impossible x
  · subst p; exact EnvelopeCase23.impossible x

#print axioms all_infeasible
end FourEdits62
