"""New-directory build of the physical joining and rigidity theorem."""
from pathlib import Path
import sys,argparse,shutil,json
D=Path(__file__).resolve().parent
sys.path.insert(0,str(D.parent/'phase71'))
from compile71 import unpack,build,digest,compile_modules,put

def main():
    p=argparse.ArgumentParser()
    p.add_argument('directory',type=Path);p.add_argument('--lean',required=True)
    p.add_argument('--receipt',type=Path)
    a=p.parse_args()
    w=a.directory.resolve()
    w.mkdir()
    seal=unpack(w,D.parent/'phase70/lean-source.tar.xz')
    exe=str(Path(shutil.which(a.lean)).resolve())
    result=compile_modules(exe,w,'base')
    result['archive_inputs']=seal
    names=['Light71','Charge72','Joint72','Frame72','Paper72','NoTwelve72','Promote72','Exceptional72']
    for n in names:
        folder=D.parent/'phase71' if n=='Light71' else D/'exceptions' if n=='Exceptional72' else D
        data=(folder/(n+'.lean')).read_bytes()
        put(w/(n+'.lean'),data)
        row=build(exe,w,n)
        result['modules'][n]=dict(sha=digest(data),**row)
        print(n,row,flush=True)
    result['cpu_s']=round(sum(q['cpu_s']for q in result['modules'].values()),3)
    if a.receipt:a.receipt.write_bytes((json.dumps(result,indent=1)+'\n').encode())
    print(result['cpu_s'],len(result['modules']))
if __name__=='__main__':main()
