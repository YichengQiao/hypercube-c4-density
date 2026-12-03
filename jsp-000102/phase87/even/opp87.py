"""Extend the phase 84 far sheet census to the two all-even cases."""
import sys
from pathlib import Path
P=Path(__file__).resolve().parent
sys.path.insert(0,str(P.parents[1]/'phase84/spectrum'))
import reverse
if __name__=='__main__':
    if not __debug__:raise RuntimeError()
    d=Path(sys.argv[1]).resolve()
    d.mkdir(exist_ok=True)
    reverse.build(d)
    reverse.here=P
    for k in [2,7]:reverse.run(d,k)
