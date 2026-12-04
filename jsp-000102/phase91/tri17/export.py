"""Verify or produce the kernel-readable labelled exceptions."""
import json,gzip,sys
from pathlib import Path
D=Path(__file__).resolve().parent
def source():
    W=json.load(gzip.open(D/'exceptions.gz'))
    rows='\n'.join('  (%d,%d,%s),'%(i,k,json.dumps(w,separators=(',',':')))for i,k,w in W).rstrip(',')
    return '''import Words91
namespace Tri17Data91
open Core75 Ledger80 Words91
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000

def data : List (Nat × Axis × List Nat) := [
'''+rows+''']

theorem valid : data.length=207 ∧
    data.all (fun q=>decide ((outside q.2.2 q.2.1).length≤3))=true:=by decide +kernel

theorem terminals (g:Graph)(i:Nat)(k:Axis)(w:List Nat)(h:(i,k,w) ∈ data)
    (f:free g)(p:represents g (edits w)):edgeCount g≤682:=by
  have r:=List.all_eq_true.mp valid.2 (i,k,w) h
  exact Words91.bound g w k f p (of_decide_eq_true r)

#print axioms valid
#print axioms terminals
end Tri17Data91
'''
if __name__=='__main__':
    assert __debug__
    f=D/'Tri17Data91.lean'
    if '--write'in sys.argv:f.write_text(source(),encoding='utf-8',newline='\n')
    else:assert f.read_text(encoding='utf-8')==source()
