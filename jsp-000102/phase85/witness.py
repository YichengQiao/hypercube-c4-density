"""Direct physical checks and independent negative controls."""
from pathlib import Path
import sys,json,time
D=Path(__file__).resolve().parent
V=D.parents[1]/'verification'
sys.path.insert(0,str(V))
from verify import audit
from check_tests import tests
def work():
    start=time.process_time()
    ok=audit(json.loads((V/'q8_odd_square_682.json').read_bytes()),8,682)
    fail=tests()
    assert ok['accepted'] and not fail['old_witness_plus_0_8']['accepted']
    obj=json.loads(json.dumps(dict(positive=ok,negative=fail)))
    f=D/'witness.json'
    if '--record'in sys.argv:f.write_text(json.dumps(dict(checked=obj,cpu=time.process_time()-start),indent=2)+'\n')
    else:assert json.loads(f.read_text())['checked']==obj
    print(ok,fail['old_witness_plus_0_8'])
if __name__=='__main__':
    if not __debug__:raise ValueError
    work()
