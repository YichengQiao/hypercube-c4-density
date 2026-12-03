"""Rebuild the original witness checks and direction classification independently."""
from compile71 import D,build,digest,shutil,Path,sys,json
from tempfile import TemporaryDirectory
def main():
    checks={}
    exe=str(Path(shutil.which(sys.argv[1])).resolve())
    with TemporaryDirectory() as t:
        for name in ['WitnessData','Certificate','DirectionProfile']:
            src=D.parent/'phase56/formal'/(name+'.lean')
            shutil.copyfile(src,Path(t)/src.name)
            checks[name]=dict(sha=digest(src.read_bytes()),**build(exe,Path(t),name))
    print(json.dumps(checks,indent=1))
    if len(sys.argv)>2:
        Path(sys.argv[2]).write_text(json.dumps(checks,indent=1)+'\n')
if __name__=='__main__':
    main()
