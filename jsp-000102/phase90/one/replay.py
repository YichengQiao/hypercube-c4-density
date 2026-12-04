"""Check accounting, or use --full to rebuild and retest from scratch."""
import argparse,tempfile,time
import check
audit=check.module(check.D/'audit.py')
from sweep import g,prep,limits,geom,density,resource,Path,json
if __name__=='__main__':
    if not __debug__:raise ValueError
    p=argparse.ArgumentParser();p.add_argument('--full',action='store_true')
    options=p.parse_args()
    cpu,wall=g.cpu(),time.monotonic()
    for n in range(2,8):check.run(None,n)
    if options.full:
        with tempfile.TemporaryDirectory()as td:
            t=Path(td);prep(t);limits(t)
            audit.build(t);audit.run(t);check.worker(t)
            for n in range(2,8):
                geom(t,n);density(t,n);check.run(t,n)
    print(json.dumps(dict(full=options.full,cpu=g.cpu()-cpu,wall=time.monotonic()-wall,
                      peak_child_KiB=resource.getrusage(-1).ru_maxrss)),flush=True)
