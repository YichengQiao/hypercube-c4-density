"""Replay one representative in isolation with exactly the source and data pins in parents.json."""
import argparse
import hashlib
import json
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import time

HERE=Path(__file__).resolve().parent
def run(root,lean):
    locked=json.loads((HERE/'parents.json').read_bytes())
    with tempfile.TemporaryDirectory(prefix='shore63-pilot-') as td:
        dst=Path(td);new=dst/'jsp-000102/phase63/shore';new.mkdir(parents=True)
        for rel,sha in locked.items():
            raw=(root/rel).read_bytes()
            assert hashlib.sha256(raw).hexdigest()==sha
            to=dst/rel;to.parent.mkdir(parents=True,exist_ok=True);to.write_bytes(raw)
        for name in ('run.py','winlean.py','catalogue.py','catalogue.json','part-000-002.json','part-000-002.zip',
                     'part-000-002-lean.json','export_row.py','parents.json','parents.py'):
            shutil.copyfile(HERE/name,new/name)
        commands=[('parents.py',),('catalogue.py',),('run.py','check','0'),('export_row.py','0',str(dst/'inspect'))]
        if lean:commands.append(('run.py','lean','0','--lean',lean))
        result=[]
        for cmd in commands:
            t=time.monotonic()
            v=subprocess.check_output([sys.executable,'-B',*cmd],cwd=new,text=True)
            item=dict(script=cmd[0],wall_s=round(time.monotonic()-t,4),output=v.strip())
            result.append(item)
        return {'parent_count':len(locked),'receipt':result}
if __name__=='__main__':
    pa=argparse.ArgumentParser();pa.add_argument('--parent-root',type=Path,default=HERE.parents[2])
    pa.add_argument('--lean');pa.add_argument('--receipt',type=Path)
    args=pa.parse_args();result=run(args.parent_root,args.lean)
    if args.receipt:args.receipt.write_text(json.dumps(result,indent=2)+'\n')
    print(result)

