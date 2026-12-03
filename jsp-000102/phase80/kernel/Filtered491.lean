import Geometry491

namespace Physical57.Row491
open Wedge56 Target56
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

def labelOpp : List Face := [(259,256,320,267),(1283,1280,1344,1291),(5,3,259,69),(326,320,832,334),(262,259,771,326),(775,771,1795,839)]
def labelNoFull : List Face := [(259,256,320,267),(1283,1280,1344,1291),(69,64,320,77),(262,256,768,270),(1286,1283,1795,1350)]
def labelParity : List Face := [(834,833,865,850),(259,256,320,267),(1283,1280,1344,1291),(260,259,387,324),(5,0,256,13),(69,64,320,77),(5,3,259,69),(13,11,267,77),(5,4,260,133),(69,68,324,197),(262,256,768,270),(326,320,832,334),(326,321,833,342),(326,322,834,358),(270,267,779,334),(1286,1283,1795,1350),(262,260,772,390),(326,324,836,454),(6,5,517,262),(70,69,581,326),(263,256,1280,271),(839,833,1857,855),(839,834,1858,871),(263,259,1283,327),(775,771,1795,839),(263,260,1284,391),(7,5,1029,263),(15,13,1037,271),(263,262,1286,775),(327,326,1350,839)]
def labelVertices : List Nat := [104]
def keptOpps := meeting.filter labelOpp.contains
def keptFree := faces.filter labelNoFull.contains
def keptParity := faces.filter labelParity.contains
def keptVertices := ends.filter labelVertices.contains
theorem enum_roles : (edges.filter t) = [833,834,267,1283,260,324,5,13,69,262,326,334,263,271,839] := by decide +kernel
theorem enum_fulls : doubles = [(834,833,865,850),(260,259,387,324),(5,0,256,13),(5,3,259,69),(13,11,267,77),(5,4,260,133),(69,68,324,197),(326,320,832,334),(326,321,833,342),(326,322,834,358),(262,259,771,326),(270,267,779,334),(262,260,772,390),(326,324,836,454),(6,5,517,262),(70,69,581,326),(263,256,1280,271),(839,833,1857,855),(839,834,1858,871),(263,259,1283,327),(271,267,1291,335),(263,260,1284,391),(7,5,1029,263),(15,13,1037,271),(263,262,1286,775),(327,326,1350,839)] := by decide +kernel
theorem enum_opps : keptOpps = labelOpp := by decide +kernel
theorem enum_frees : keptFree = labelNoFull := by decide +kernel
theorem enum_parities : keptParity = labelParity := by decide +kernel
theorem enum_vs : keptVertices = labelVertices := by decide +kernel

end Physical57.Row491
