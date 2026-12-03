"""Optional discovery input regeneration using the verified 101bank."""
from pathlib import Path
import sys,hashlib,json,subprocess,tempfile,gzip
P=Path(__file__).resolve().parent
J=P.parents[1]
sys.path.insert(0,str(J/"phase83/loose"))
import five
def sample(bank,period,k,exe,path):
    if k==3:
        q=[40,40,42,43,43];h=[19,19,21,21,21]
        targets=set(tuple(sorted([24]+[x-y for x,y in zip(q,v)]))for v in five.it.permutations(h))
        high=[r[:6]for r in five.upper(101)if tuple(sorted(x.bit_count()for x in r[:6]))in targets]
        inp=''.join(' '.join(map(str,r))+'\n'for r in [q,[1],h,[len(high)],*high]).encode()
    else:inp=five.payload(101,k)
    with tempfile.TemporaryFile()as payload:
        payload.write(inp);payload.seek(0)
        with subprocess.Popen([exe,bank,str(period),'24'],stdin=payload,stdout=subprocess.PIPE)as worker:
            if k==1:
                data=worker.stdout.read(96*56)
                worker.terminate()
                worker.wait()
            else:
                data=worker.stdout.read()
                assert worker.wait()==0
    assert data==gzip.decompress((P/f'sample{k}.gz').read_bytes())
    path.write_bytes(data)
    print(k,period,hashlib.sha256(data).hexdigest(),flush=True)
if __name__=='__main__':
    if not __debug__:raise RuntimeError()
    bank=Path(sys.argv[1])
    assert hashlib.sha256(bank.read_bytes()).hexdigest()==json.loads((J/'phase83/loose/101bank.json').read_bytes())['checked']['sha']
    d=Path(sys.argv[2]);d.mkdir(exist_ok=True)
    with tempfile.TemporaryDirectory()as t:
        five.build(Path(t))
        for k,n in [(1,40),(3,1)]:
            sample(bank,n,k,Path(t)/'solve',d/str(k))
