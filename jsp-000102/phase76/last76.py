"""Append sector, column, seed and conditional facet checks to the modular build."""
from pathlib import Path
import build76 as c
import sys,shutil
MORE=['next/Sectors76','next/Shortcut76','outside/Outside76','lp/Translate76','meet/Facet76']
MORE+=['../phase56/formal/'+n for n in ['WitnessData','Certificate','DirectionProfile']]
if __name__=='__main__':
    a=c.prev.clean74.last73
    a.D=c.D
    a.EXTRA=MORE
    src=c.D/'outside/prices.txt'
    target=Path(sys.argv[1])/'prices.txt'
    assert not target.exists() or src.read_bytes()==target.read_bytes()
    shutil.copyfile(src,target)
    a.finish()
