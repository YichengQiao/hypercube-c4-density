import sys,json,hashlib,tempfile
from pathlib import Path
D=Path(__file__).resolve().parent
sys.path.insert(0,str(D.parent/'one'))
import tails
def cases():
    raw=(Path(sys.argv[1])/'reps').read_bytes()
    assert hashlib.sha256(raw).hexdigest()==json.loads((D/'key.json').read_bytes())['checked'][1]
    w=raw.splitlines()
    for block in json.loads((D/'field0.json').read_bytes())['checked'][1]:
        for i,*ms in block[-1]:
            if i in json.loads((D/'later.json').read_bytes())['checked'][-1][-1]:
                for m in ms:yield 'triple17',i,m,list(map(int,w[i].split()))
if __name__=='__main__':
    if not __debug__:raise ValueError
    tails.cases=cases;tails.P=D
    with tempfile.TemporaryDirectory()as tmp:tails.main(Path(tmp))
