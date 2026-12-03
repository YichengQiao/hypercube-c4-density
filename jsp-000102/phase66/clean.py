"""Check pinned sources and build in a fresh directory. Standard library only."""
import argparse, ctypes, hashlib, json, os, shutil, subprocess, sys, tempfile, time
from pathlib import Path
D=Path(__file__).resolve().parent
J=D.parent
MODULES={'phase56/formal': ['WitnessData', 'Certificate', 'DirectionProfile', 'CubeGeometry', 'Thinning'], 'phase62/global': ['Full62', 'Lift62'], 'phase63/global': ['Parity63', 'Triple63'], 'phase64/global': ['Matching64'], 'phase65/global': ['Axis65'], 'phase63/transfer': ['Transfer63'], 'phase66/characters': ['Geometry66', 'Character66', 'Low66', 'Physical66', 'Normalize66', 'Sorted66'], 'phase66/global': ['Signed66', 'Tariff66'], 'phase66/construction': ['Capacity66'], 'phase66/audit448': ['StarPrice66', 'FiveTotals66', 'Tariff31']}
def main():
    p=argparse.ArgumentParser()
    p.add_argument('--lean',type=Path,required=True);p.add_argument('--receipt',type=Path);a=p.parse_args()
    lean=a.lean.resolve();ver=subprocess.check_output([lean,'--version'],text=True).strip()
    assert 'version 4.19.0' in ver,ver
    lock=json.loads((D/'lean-sources.json').read_bytes());out=[]
    with tempfile.TemporaryDirectory(prefix='eight-cube-66-') as t:
        dest=Path(t)
        for name,digest in lock.items():
            data=(J/name).read_bytes();assert hashlib.sha256(data).hexdigest()==digest,name
            (dest/Path(name).name).write_bytes(data)
        env=dict(os.environ,LEAN_PATH=t)
        for source,names in MODULES.items():
            for name in names:
                start=time.monotonic()
                if os.name!='nt':
                    import resource
                    before=resource.getrusage(resource.RUSAGE_CHILDREN)
                proc=subprocess.Popen([str(lean),'-j','1','-DwarningAsError=true','-o',name+'.olean',str(dest/(name+'.lean'))],
                                      cwd=t,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
                output=proc.communicate()[0]
                if proc.returncode or 'sorryAx' in output:raise RuntimeError(name+'\n'+output)
                if os.name=='nt':
                    from ctypes import wintypes
                    clocks=[ctypes.c_uint64() for _ in range(4)]
                    assert ctypes.windll.kernel32.GetProcessTimes(wintypes.HANDLE(int(proc._handle)),*[ctypes.byref(z) for z in clocks])
                    cpu=(clocks[2].value+clocks[3].value)/1e7
                else:
                    after=resource.getrusage(resource.RUSAGE_CHILDREN)
                    cpu=after.ru_utime+after.ru_stime-before.ru_utime-before.ru_stime
                row=dict(module=name,sha256=lock[source+'/'+name+'.lean'],cpu_s=round(cpu,3),
                         wall_s=round(time.monotonic()-start,3),axioms=output.strip().splitlines())
                out.append(row);print(name,row['cpu_s'],flush=True)
    if a.receipt:a.receipt.write_text(json.dumps(dict(version=ver,cpu_s=round(sum(r['cpu_s'] for r in out),3),modules=out),indent=1)+'\n')
if __name__=='__main__':main()
