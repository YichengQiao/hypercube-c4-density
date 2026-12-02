"""Run Windows Lean and report its process CPU and high-water working set."""
import ctypes
from ctypes import wintypes
import json
import os
from pathlib import Path
import subprocess
import sys
import shutil
import tempfile
import time

if __name__=="__main__":
    lean,source=sys.argv[1:]
    # Lean's own files are read repeatedly. Windows-local staging avoids
    # traversing the WSL network mount for every reflected input fragment.
    stage=tempfile.TemporaryDirectory(prefix="shore63-lean-")
    base=stage.name
    path=Path(source)
    for name in (path.name,"full.txt","core.txt","core.ids","dense.lrat"):
        shutil.copyfile(path.parent/name,Path(base)/name)
    source=str(Path(base)/path.name)
    start=time.monotonic()
    p=subprocess.Popen([lean,"-j1","-DwarningAsError=true",source],cwd=base,
        env={**os.environ,"LEAN_PATH":base},stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
    out=p.communicate()[0].decode("utf-8",errors="replace")
    if p.returncode:raise RuntimeError(out)
    handle=wintypes.HANDLE(int(p._handle))
    ts=[ctypes.c_uint64() for _ in range(4)]
    assert ctypes.windll.kernel32.GetProcessTimes(handle,*(ctypes.byref(x) for x in ts))
    class Memory(ctypes.Structure):
        _fields_=[("size",wintypes.DWORD),("faults",wintypes.DWORD)]+[(k,ctypes.c_size_t)
            for k in ("peak","ws","ppp","pp","pnp","np","page","peakpage")]
    mem=Memory();mem.size=ctypes.sizeof(mem)
    assert ctypes.windll.psapi.GetProcessMemoryInfo(handle,ctypes.byref(mem),mem.size)
    print(json.dumps(dict(output=out.strip(),cpu_s=(ts[2].value+ts[3].value)/1e7,
        wall_s=time.monotonic()-start,peak_KiB=mem.peak//1024)))

