from pathlib import Path
import sys,gzip,json,tempfile,inspect,hashlib
HERE=Path(__file__).resolve().parent
J=HERE.parents[1]
sys.path.insert(0,str(J/'phase85/q5'))
from ledger import *
import ledger
def base(t,n):
    A=json.load(gzip.open(D/'tables.json.gz'))
    for k,r in A.items():(t/k).write_text(r)
    e=dict(vars(ledger));e['Q']={1:(40,41,43,44,51),3:(40,42,43,43,51)}[n]
    s=inspect.getsource(ledger.build).replace("if links and gap(x)+gap(y)<2:return lk[key(x,y)]","if links and key(x,y) in lk:return min(lk[key(x,y)],capacity(x,y))")
    s=s.replace('for j in range(2):','for j in range(4):').replace("d/f'l{j}'","d/(f'l{j}'if j<2 else f'a{j}')")
    exec(s,e);return e['build'](t,True)
if __name__=='__main__':
    start=cpu()
    t=Path('/tmp/x87');t.mkdir(exist_ok=True)
    for n in (3,1):base(t,n)
    print(cpu()-start)
