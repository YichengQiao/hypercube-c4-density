"""Build an empty public-only directory and replay the three stage-64 layer studies there."""
from pathlib import Path
from hashlib import sha256
import argparse, json, os, resource, shutil, subprocess, sys, tempfile, time

HERE=Path(__file__).resolve().parent;STAGE=HERE.parent;REPO=STAGE.parents[1]
OLD=['tools/seed-recipes.json','verification/q8_odd_square_682.json',
     'jsp-000102/phase60/tournament/representatives.txt.gz','jsp-000102/phase57/layers/facet-0.json',
     'jsp-000102/phase57/layers/facet-1.json']
CATALOGUE=['census/conditions.py','census/conditional-prices.json.gz','census/facet302.json']
PATCHED=['layers/gallery.py','layers/gallery.json','layers/stage54-edits.json','extend302/pool.json']
COMMANDS=[('layers','gallery.py'),('extend302','pool.py'),('layers','replay.py'),
          ('extend302','pairs.py'),('extend302','closure.py --full'),('extend302','cells.py'),
          ('extend302','coherent.py'),('extend302','small.py'),('extend302','dual.py'),
          ('extend302','price_transfer.py'),('unrestricted302','real.py'),('unrestricted302','model.py')]
LONG=[('layers','replay.py --full'),('layers','mixed_extended.py'),('layers','tail.py')]
def digest(p):return sha256(p.read_bytes()).hexdigest()
def dcpu():
    u=resource.getrusage(resource.RUSAGE_CHILDREN);return u.ru_utime+u.ru_stime
def hashtext(v):return sha256(json.dumps(v,sort_keys=True,separators=(',',':')).encode()).hexdigest()
def run(a):
    public=a.public_root.resolve() if a.public_root else (REPO if (REPO/'tools/seed-recipes.json').is_file() else REPO/'public-release')
    base=public/'jsp-000102/phase64'
    payload={n:public/n for n in OLD}
    for name in CATALOGUE:payload['jsp-000102/phase64/'+name]=base/name
    for dirname in ('layers','extend302','unrestricted302'):
        for p in (base/dirname).iterdir():
            if p.suffix in ('.py','.cpp','.hpp','.json','.gz','.edges','.txt') and p.name not in ('portable-cold.json','portable.py'):
                payload['jsp-000102/phase64/'+dirname+'/'+p.name]=p
    # The only release-candidate overlay; every other input comes from the public checkout.
    for name in PATCHED:payload['jsp-000102/phase64/'+name]=STAGE/name
    hashes={name:digest(p) for name,p in payload.items()}
    env={k:v for k,v in os.environ.items() if k not in ('PYTHONPATH','PYTHONHOME')}
    env.update(PYTHONNOUSERSITE='1',PYTHONDONTWRITEBYTECODE='1',OPENBLAS_NUM_THREADS='1',OMP_NUM_THREADS='1')
    start=time.monotonic();c0=dcpu()+time.process_time()
    results=[]
    with tempfile.TemporaryDirectory() as tmp:
        root=Path(tmp);target=root/'jsp-000102/phase64'
        for name,p in payload.items():
            out=root/name;out.parent.mkdir(parents=True,exist_ok=True);shutil.copyfile(p,out)
        assert not (root/'public-release').exists() and not (root/'jsp-000102/phase51').exists()
        for folder,command in COMMANDS+(LONG if a.full else []):
            t=time.monotonic();c=dcpu()
            proc=subprocess.run([sys.executable,'-B',*command.split()],cwd=target/folder,env=env,check=True,capture_output=True)
            results.append(dict(folder=folder,command=command,cpu_seconds=round(dcpu()-c,3),
                                wall_seconds=round(time.monotonic()-t,3),status='passed'))
            print(folder,command,'passed',flush=True)
        assert all(digest(root/name)==h for name,h in hashes.items())
    receipt=dict(public_historical_inputs={n:hashes[n] for n in OLD},public_sources=sorted(hashes),
       content_sha256=hashtext(hashes),runs=results,
       cpu_seconds=round(dcpu()+time.process_time()-c0,3),wall_seconds=round(time.monotonic()-start,3),
       peak_kib=max(resource.getrusage(resource.RUSAGE_SELF).ru_maxrss,resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss))
    if a.record:(HERE/'portable-cold.json').write_text(json.dumps(receipt,indent=1)+'\n')
    print({k:receipt[k] for k in ('content_sha256','cpu_seconds','wall_seconds','peak_kib')})
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--public-root',type=Path);p.add_argument('--full',action='store_true');p.add_argument('--record',action='store_true')
    run(p.parse_args())
