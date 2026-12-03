"""After the main clean build, check both conditional seven-cube maximum statements."""
import argparse
from compile71 import D,Path,put,digest,build,shutil,json
def main():
    p=argparse.ArgumentParser()
    p.add_argument('build',type=Path)
    p.add_argument('inputs',type=Path)
    p.add_argument('--lean',required=True)
    p.add_argument('--receipt',type=Path)
    a=p.parse_args()
    w=a.build.resolve()
    exe=str(Path(shutil.which(a.lean)).resolve())
    src={}
    for f in [*a.inputs.iterdir(),D/'Sharp71.lean']:
        if f.name=='modules.txt':continue
        assert f.suffix in ('.lean','.edges','.txt','.ids','.lrat')
        buf=f.read_bytes()
        src[f.name]=digest(buf)
        put(w/f.name,buf)
    modules={n:build(exe,w,n) for n in ('C50','Winner72','Sharp71')}
    print(modules['Sharp71'])
    if a.receipt:
        a.receipt.write_text(json.dumps(dict(inputs=src,modules=modules),indent=1)+'\n')
if __name__=='__main__':
    main()
