"""Read-only quick audit or rebuild all labelled geometries and far placements."""
import argparse,gzip,hashlib,json,subprocess,sys
from pathlib import Path
D=Path(__file__).resolve().parent
def run(script,*args):subprocess.run([sys.executable,'-B',D/script,*args],check=True,cwd=D)
def aggregate():
    docs=[json.loads(f.read_bytes())['checked'] for f in [D/'extend-12.json']+[D/f'shard-{i}.json' for i in range(7)]]
    allids=[i for doc in docs for i in doc['chart_ids']];assert sorted(allids)==list(range(3648))
    R=[r for doc in docs for r in doc['joint']];assert all(r[2]=='ALL' for r in R) and len(R)==3648
    tail=json.loads((D/'tail.json').read_bytes())['checked']; active=sorted(i for doc in docs for i in doc['open_ids'])
    assert len(active)==64 and tail['chart_ids']==active and not tail['open_ids'] and tail['extra_physical']['rows']==117
    num=[sum(int(r[i]) for r in R) for i in (1,3,4,7)]
    assert num==[5659953,1328530,171827,13176]
    physical=json.loads(gzip.decompress((D/'tail-physical.json.gz').read_bytes()))
    b=json.dumps(physical,separators=(',',':')).encode();s=hashlib.sha256(b).hexdigest()
    independent=json.loads((D/'tailcheck.json').read_bytes())['checked']
    assert tail['extra_physical']['sha256']==s==independent['input_sha256'] and independent['physical_rows']==117
    assert sum(d['far_choices'] for d in docs)==1893287 and sum(d['remaining_pairs'] for d in docs)==13176
    print('catalogued near graphs',len(allids),'far pairs through four stages',num,'all 117 difficult endpoints independently closed',flush=True)
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--full',action='store_true');a=p.parse_args()
    if a.full:
        run('project.py');run('k4.py');run('family.py');run('extend.py','12');run('run_shards.py');run('extend.py','12','--tail')
    run('audit.py');run('tailcheck.py');aggregate()

