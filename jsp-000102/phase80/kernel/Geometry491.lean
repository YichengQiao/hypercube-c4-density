import Projection

namespace Physical57.Row491
open Wedge56 Target56
set_option maxRecDepth 100000
set_option maxHeartbeats 5000000

def switches : List Nat := [5, 13, 69, 260, 262, 263, 267, 271, 324, 326, 334, 833, 834, 839, 1283]
def t (e : Nat) := switches.contains e

def singles := faces.filter (oddFace t)
def doubles := faces.filter (twiceTouched t)
def meeting := faces.filter (touched t)
def ends := vertices.filter (endPoint t)

/-- These lists are literally filtered from the full cube. The equality with `edges.filter t`
also certifies that all switches are distinct legal edges. -/
theorem geometry :
    (edges.filter t).length = 15 ∧ switches.all edges.contains = true ∧ switches.Nodup ∧
    singles.length = 53 := by decide +kernel
end Physical57.Row491
