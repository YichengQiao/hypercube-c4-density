"""Prepare the 546 physical LRAT bundles and optionally compile a fresh source tree."""
from lean import *
import lean,time
lean.FULL=True
def component(path):
    return sha(path.read_bytes())
def plan(wd):
    start=cpu();timer=time.monotonic()
    mods,files=packets(wd,not (D/'full-alt.json.gz').exists())
    print('packets',cpu()-start,flush=True)
    meta=dict(mods=mods,files=files,prep_cpu_s=cpu()-start,prep_wall_s=time.monotonic()-timer)
    (wd/'manifest.json').write_text(json.dumps(meta))
    return meta
if __name__=='__main__':
    wd=Path(sys.argv[1]);wd.mkdir(parents=True,exist_ok=False)
    plan(wd)
