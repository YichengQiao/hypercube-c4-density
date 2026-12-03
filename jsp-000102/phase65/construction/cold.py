"""Copy only the public primary inputs into an empty directory, then replay."""
import hashlib,json,resource,shutil,subprocess,sys,tempfile,time
from pathlib import Path
D=Path(__file__).resolve().parent
def cpu():
    return sum(sum(resource.getrusage(r)[:2]) for r in (resource.RUSAGE_SELF,resource.RUSAGE_CHILDREN))
primary=['replay.py','board.py','block.cpp','branch_price.py','prices.py','colors.py','local.py',
         'source.edges','one-square.edges','physical.json','census.txt','occupancy.txt','colorings.json',
         'prices.json','branch-price.json','branch-old-6.json','lean_data.py','lean_colors.py','Matching65.lean']
inherited=['phase64/layers/physical.py','phase64/layers/matching.hpp']
paths=[Path('phase65/construction')/f for f in primary]+list(map(Path,inherited))
root=D.parents[1]
def main():
    cpu0=cpu();clk=time.monotonic()
    with tempfile.TemporaryDirectory() as name:
        dest=Path(name);result={}
        for rel in paths:
            data=(root/rel).read_bytes();result[str(rel)]=hashlib.sha256(data).hexdigest()
            out=dest/rel;out.parent.mkdir(parents=True,exist_ok=True);out.write_bytes(data)
        log=[]
        for file in ['replay.py','lean_data.py','lean_colors.py']:
            p=subprocess.run([sys.executable,'-B',file],cwd=dest/'phase65/construction',capture_output=True,text=True,check=True)
            log.append(dict(file=file,stdout=p.stdout.strip()))
    record=dict(files=result,commands=log)
    cost=dict(cpu=round(cpu()-cpu0,3),wall=round(time.monotonic()-clk,3),
        peak_kib=max(resource.getrusage(r).ru_maxrss for r in [resource.RUSAGE_SELF,resource.RUSAGE_CHILDREN]))
    path=D/'cold.json'
    if '--record' in sys.argv:path.write_text(json.dumps(dict(checked=record,cost=cost),indent=2)+'\n')
    else:assert record==json.loads(path.read_text())['checked']
    print(cost)
if __name__=='__main__':main()
