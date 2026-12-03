"""Generate the same physical matcher with two size-132 far sheets."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'far'))
from build import make,graph
if __name__=='__main__':
    w=Path(sys.argv[1]);make(w)
    f=w/'common.hpp';s=f.read_text()
    assert s.count('==263')==1
    f.write_text(s.replace('==263','==264'))
    with (w/'bank').open('w')as v:
        for g in graph(132):print(*g[:7],file=v)
