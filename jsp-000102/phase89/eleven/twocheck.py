"""Verify the two fully recorded chart streams after changing anchor cleanup."""
from eleven import *
init()
def check(d):
 for a in targets(2):
    _,table=geo(d,2,a)
    assert table==json.load(gzip.open(T/f'm2a{a}.gz'))['checked'][0]
    print(a,table[1],table[-1],cpu(),flush=True)
if __name__=='__main__':
 if not __debug__:raise ValueError()
 if len(sys.argv)==2:check(Path(sys.argv[1]))
 else:
    with tempfile.TemporaryDirectory()as temp:
        d=Path(temp)
        compile89(d)
        check(d)
