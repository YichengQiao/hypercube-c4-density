"""Complete a fresh clean73.py build with the final branch and original controls."""
from clean73 import *
EXTRA=['Buckets73','odd58/Odd58','Final73','../phase56/formal/WitnessData',
       '../phase56/formal/Certificate','../phase56/formal/DirectionProfile']
def finish():
    p=argparse.ArgumentParser()
    p.add_argument('directory',type=Path)
    p.add_argument('--lean',required=True)
    p.add_argument('--receipt',type=Path,required=True)
    a=p.parse_args()
    w=a.directory.resolve()
    exe=str(Path(shutil.which(a.lean)).resolve())
    result=json.loads(a.receipt.read_bytes())
    for n,v in result['modules'].items():
        assert (w/(n+'.olean')).is_file() and digest((w/(n+'.lean')).read_bytes())==v['sha']
    for n in EXTRA:
        name=Path(n).name
        assert name not in result['modules']
        data=(D/(n+'.lean')).read_bytes()
        put(w/(name+'.lean'),data)
        row=build(exe,w,name)
        result['modules'][name]=dict(sha=digest(data),**row)
        print(name,row,flush=True)
    result['cpu_s']=round(sum(q['cpu_s']for q in result['modules'].values()),3)
    a.receipt.write_bytes((json.dumps(result,indent=1)+'\n').encode())
    print(result['cpu_s'],len(result['modules']))
if __name__=='__main__':finish()
