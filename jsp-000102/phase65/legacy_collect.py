"""Build the small phase-53 ledger bundle from an older full research checkout."""
import hashlib, json, os, runpy, sys, zipfile
from pathlib import Path
D=Path(__file__).resolve().parent
J=D.parent
opened=set()
def observe(event,args):
    if event=='open' and isinstance(args[0],str):
        p=Path(args[0]).resolve()
        if p.is_relative_to(J) and p.is_file() and p.suffix in ('.py','.gz','.json') and not p.is_relative_to(D):
            opened.add(p)
sys.dont_write_bytecode=True
sys.addaudithook(observe)
f=J/'phase53/finite/replay.py'
sys.argv=[str(f),'--ledger']
runpy.run_path(str(f),run_name='__main__')
with zipfile.ZipFile(D/'ledger53.zip','w',compression=zipfile.ZIP_DEFLATED) as z:
    for p in sorted(opened):
        info=zipfile.ZipInfo(p.relative_to(J).as_posix(),date_time=(2026,12,3,0,0,0));info.compress_type=zipfile.ZIP_DEFLATED
        z.writestr(info,p.read_bytes())
print('archived',len(opened),'files')
