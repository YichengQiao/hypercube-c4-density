import Words91
namespace ArmsData92
open Core75 Ledger80 Words91
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000

def data : List (Nat × Axis × List Nat) := [
  (17828,3,[1027,1035,1043,1051,1059,1067,1075,1083,7,11,19,27,35,43,51,0,1]),
  (17829,3,[1027,1035,1043,1051,1059,1067,1075,1083,7,11,19,27,35,43,59,0,1]),
  (17830,3,[1027,1035,1043,1051,1059,1067,1075,1083,7,11,19,27,35,43,59,1,2]),
  (17831,3,[1027,1035,1043,1051,1059,1067,1075,1083,7,11,19,27,43,51,59,0,2]),
  (79669,3,[1027,1035,1043,1051,1059,1067,1075,1114,1129,127,3,19,27,35,43,51,59]),
  (79670,3,[1027,1035,1043,1051,1059,1067,1075,1114,1129,127,11,19,27,35,43,51,59])]

theorem valid : data.length=6 ∧
    data.all (fun q=>decide ((outside q.2.2 q.2.1).length≤3))=true:=by decide +kernel

theorem terminals (g:Graph)(i:Nat)(k:Axis)(w:List Nat)(h:(i,k,w) ∈ data)
    (f:free g)(p:represents g (edits w)):edgeCount g≤682:=by
  have r:=List.all_eq_true.mp valid.2 (i,k,w) h
  exact Words91.bound g w k f p (of_decide_eq_true r)

#print axioms valid
#print axioms terminals
end ArmsData92
