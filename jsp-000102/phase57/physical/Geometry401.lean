import Projection

namespace Physical57.Row401
open Wedge56 Target56
set_option maxRecDepth 100000
set_option maxHeartbeats 5000000

def switches : List Nat := [1,15,35,65,66,68,71,74,76,79,101,102,1027,1093,1094]
def t (e : Nat) := switches.contains e

def singles := faces.filter (oddFace t)
def doubles := faces.filter (twiceTouched t)
def meeting := faces.filter (touched t)
def ends := vertices.filter (endPoint t)

/-- These lists are literally filtered from the full cube. The equality with `edges.filter t`
also certifies that all switches are distinct legal edges. -/
theorem geometry :
    (edges.filter t).length = 15 ∧ switches.all edges.contains = true ∧ switches.Nodup ∧
    singles.length = 53 ∧ doubles.length = 26 ∧ meeting.length = 79 ∧ ends.length = 19 ∧
    ends = [0,1,2,4,8,9,10,12,13,24,25,44,76,128,129,136,137,168,200] := by decide +kernel

end Physical57.Row401



