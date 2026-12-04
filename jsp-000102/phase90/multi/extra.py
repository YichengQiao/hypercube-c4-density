"""Replay the larger set of deletion masks directly from the published charts."""
import tempfile,gzip,sys
import scalar,geo,density
from pathlib import Path
if not __debug__:raise RuntimeError()
with tempfile.TemporaryDirectory() as td:
    t=Path(td)
    (t/'large.txt').write_bytes(gzip.decompress((geo.D/'charts.gz').read_bytes()))
    geo.g.cc(geo.J/'phase81/axis/upper.cpp',t/'upper')
    density.prep(t)
    scalar.run(t)
