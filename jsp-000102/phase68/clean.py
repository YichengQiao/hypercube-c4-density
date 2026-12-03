"""Check pinned sources and build in a fresh directory. Standard library only."""
import argparse, ctypes, hashlib, json, os, shutil, subprocess, sys, tempfile, time
from pathlib import Path
D=Path(__file__).resolve().parent
J=D.parent
MODULES={'phase56/formal': ['WitnessData', 'Certificate', 'DirectionProfile', 'CubeGeometry', 'Thinning'], 'phase62/global': ['Full62'], 'phase63/transfer': ['Transfer63'], 'phase66/characters': ['Geometry66', 'Character66', 'Low66', 'Physical66', 'Normalize66', 'Sorted66'], 'phase67/facets': ['Shore67', 'Facet67', 'Columns67', 'Tripod67', 'Measure67', 'Layer67', 'Address67', 'Relabel67', 'Eleven67', 'Paper67'], 'phase68/cuts': ['Parity68'], 'phase68/joint': ['Slots68', 'Four68', 'Margin68', 'Slices68'], 'phase68/construction': ['Witness297'], 'phase68/next12': ['Witness300'], 'phase68/eleven': ['Paper68']}
def main():
    p=argparse.ArgumentParser()
    p.add_argument('--lean',type=Path,required=True);p.add_argument('--receipt',type=Path);a=p.parse_args()
    lean=a.lean.resolve();ver=subprocess.check_output([lean,'--version'],text=True).strip()
    assert 'version 4.19.0' in ver and '6caaee842e94' in ver,ver
    lock=json.loads((D/'lean-sources.json').read_bytes());out=[]
    with tempfile.TemporaryDirectory(prefix='eight-cube-68-') as t:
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
