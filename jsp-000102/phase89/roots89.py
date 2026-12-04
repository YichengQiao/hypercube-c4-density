"""Extract the exact far-face masks in ledger order."""
from pathlib import Path
import gzip,json,sys
D=Path(__file__).resolve().parent
def data():
    ledger=json.load(gzip.open(D.parent/'phase84/spectrum/exact.json.gz'))
    text='import Std\nnamespace Roots89\n'
    for k,n,f in [(9,91,[47,44,44,43,43,43,37]),(8,161,[47,44,44,44,43,42,37])]:
        q=ledger[str(k)]
        a=[sum((u[i]+(u[6+i]<<32))<<(64*i) for i in range(6))+(t<<384)for u,z in q for t in z]
        assert len(a)==len(set(a))==n and all([(m>>(64*i)&((1<<64)-1)).bit_count()for i in range(7)]==f for m in a)
        text+=f'def far{k}:List Nat:=[\n'+',\n'.join(str(x) for x in a)+']\n'
    return (text+'end Roots89\n').encode()
if __name__=='__main__':
    d=D/'Roots89.lean';s=data()
    if '--record'in sys.argv:d.write_bytes(s)
    assert d.read_bytes()==s
