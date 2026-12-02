"""Direct two-layer search at total horizontal addition radius six."""
import hashlib,json,subprocess,sys,tempfile,time,resource
from pathlib import Path
HERE=Path(__file__).resolve().parent
def main(record):
    t=time.monotonic();f=HERE.parents[1]/'phase56/formal/A-one-square.edges'
    with tempfile.TemporaryDirectory() as d:
        exe=Path(d)/'two'
        subprocess.run(['g++','-O3','-mpopcnt','-std=c++20',HERE/'trades.cpp','-o',exe],check=True)
        lines=subprocess.check_output([exe,'6','10000000'],input=f.read_bytes()).decode().splitlines()
    assert lines[0]=='COMPLETE 5723991 415149'
    out=[]
    for line in lines[1:]:
        left,right=line.split(':');t0,n,d,viable,best,*a=map(int,left.split());r=list(map(int,right.split()))
        out.append(dict(t=t0,nodes=n,smallest_deletion_count=d,eligible_visits=viable,best=best if viable else None,add=a,remove=r))
    assert [(r['t'],r['best']) for r in out if r['eligible_visits']]==[(0,682),(3,682),(6,681)]
    checked=dict(physical_input_sha256=hashlib.sha256(f.read_bytes()).hexdigest(),search_status=lines[0],depths=out)
    dest=HERE/'joint-small.json'
    if record:dest.write_text(json.dumps(dict(checked=checked,cpu_s=sum(sum(resource.getrusage(r)[:2]) for r in (resource.RUSAGE_SELF,resource.RUSAGE_CHILDREN)),wall_s=time.monotonic()-t),indent=2)+'\n')
    else:assert json.loads(dest.read_bytes())['checked']==checked
    print(lines[0],[(r['t'],r['best']) for r in out if r['eligible_visits']])
if __name__=='__main__':main('--record' in sys.argv)
