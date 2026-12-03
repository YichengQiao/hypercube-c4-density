"""Compile dependencies and all deduction modules from source only."""
from pathlib import Path
import sys,argparse,shutil,json
D=Path(__file__).resolve().parent
sys.path.insert(0,str(D.parent/'phase71'))
from compile71 import unpack,build,digest,compile_modules,put
NAMES=['../phase71/Light71','../phase72/Charge72','../phase72/Joint72','../phase72/Frame72',
       '../phase72/Paper72','near247/Prism73','Packing73','Columns73','Joint73','z37/Small73',
       'split58/Mixed73','Cases73','Terminal73','stars/Stars73']
def main():
    p=argparse.ArgumentParser()
    p.add_argument('directory',type=Path)
    p.add_argument('--lean',required=True)
    p.add_argument('--receipt',type=Path)
    p.add_argument('--certificate',action='store_true')
    a=p.parse_args()
    w=a.directory.resolve()
    w.mkdir()
    exe=str(Path(shutil.which(a.lean)).resolve())
    if a.certificate:
        import subprocess
        version=subprocess.check_output([exe,'--version'],text=True).strip()
        assert 'version 4.19.0,' in version
        result=dict(version=version,modules={},archive_inputs=unpack(w,D/'near246/facet73.tar.xz'))
        names=(w/'modules.txt').read_text().split()
    else:
        key=unpack(w,D.parent/'phase70/lean-source.tar.xz')
        result=compile_modules(exe,w,'base')
        result['archive_inputs']=key
        names=NAMES
    for n in names:
        name=Path(n).name
        assert name.replace('_','').isalnum()
        data=((w if a.certificate else D)/(n+'.lean')).read_bytes()
        put(w/(name+'.lean'),data)
        row=build(exe,w,name)
        result['modules'][name]=dict(sha=digest(data),**row)
        print(name,row,flush=True)
    result['cpu_s']=round(sum(q['cpu_s']for q in result['modules'].values()),3)
    if a.receipt:a.receipt.write_bytes((json.dumps(result,indent=1)+'\n').encode())
    print(result['cpu_s'],len(result['modules']))
if __name__=='__main__':main()
