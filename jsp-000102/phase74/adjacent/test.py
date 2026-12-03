from pathlib import Path
import sys
H=Path(__file__).resolve().parent
sys.path.insert(0,str(H.parent/'walk'))
from run import *
def data():
    seeds=[J/'phase56/layers-a/pool-299-0.edges',J/'phase62/layers/source-legal.edges',D/'nonodd.edges']
    assert [stats(p)for p in seeds]==json.loads((D/'result.json').read_bytes())['checked']['sources']
    return ('3\n'+''.join(p.read_text().strip()+'\n' for p in seeds)).encode()
def main(pilot,rec):
    t=cpu()
    pre=''.join((D/p).read_text().split('int main(')[0]for p in ['walk.cpp','stars.cpp','separate.cpp'])
    pre+=(H/'local.cpp').read_text()
    tail=(D/'full.cpp').read_text().replace('vector<Bank>','vector<Family>')
    if pilot:tail=tail.split('long nt=0')[0]+'}'
    with tempfile.TemporaryDirectory()as td:
        exe=Path(td)/'run';sol=Path(td)/'winner.edges'
        subprocess.run(['g++','-std=c++20','-O3','-march=native','-x','c++','-','-o',exe],input=(pre+tail).encode(),check=True)
        res=subprocess.run([exe,'0',sol],input=data(),capture_output=True,timeout=65)
        if res.returncode:print(res.stderr[-1000:]);res.check_returncode()
        if sol.exists():
            shutil.copyfile(sol,H/'winner.edges')
            print(stats(sol));return
    bank=[list(map(int,r.split()))for r in res.stderr.splitlines()]
    rows=[list(map(int,l.split()))for l in res.stdout.splitlines()]
    assert len(bank)==48
    ck=dict(bank=bank,rows=rows[:-1],counts=rows[-1]+list(map(sum,zip(*rows[:-1])))[2:]if rows else [])
    out=dict(checked=ck,cpu_s=cpu()-t,peak_kib=resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss)
    dest=H/('estimate.json'if pilot else 'result.json')
    if rec:dest.write_text(json.dumps(out,indent=1)+'\n')
    if dest.exists():assert json.loads(dest.read_text())['checked']==ck
    print(list(map(sum,zip(*bank))),list(map(max,zip(*bank))),ck['counts'],out['cpu_s'],out['peak_kib'])
if __name__=='__main__':main('--pilot'in sys.argv,'--record'in sys.argv)
