"""Bind physical rows, export matching witnesses, and compile both in a clean directory."""
import argparse,os,sys,tempfile,time,subprocess,shutil
from export import D,DATA,generate,Path,hashlib,json
def main():
    p=argparse.ArgumentParser()
    p.add_argument('--lean',required=True,type=Path)
    p.add_argument('--record',action='store_true')
    args=p.parse_args()
    tool=args.lean.resolve()
    version=subprocess.check_output([tool,'--version'],text=True).strip()
    assert '4.19.0,'in version and '6caaee842e94'in version
    folder=None
    native=os.name!='nt'and tool.suffix=='.exe'
    if native:
        win=subprocess.check_output(['python.exe','-c','import tempfile;print(tempfile.gettempdir())'],text=True).strip()
        folder=subprocess.check_output(['wslpath','-u',win],text=True).strip()
    start=time.process_time();wall=time.monotonic()
    compiler=D.parents[1]/'phase68/h11sat/compile.py'
    digest=lambda b:hashlib.sha256(b).hexdigest()
    modules=['Sites71','Matches71']
    hashes={p.name:digest(p.read_bytes())for p in [DATA,compiler,D/'export.py',D/'replay.py']}
    with tempfile.TemporaryDirectory(dir=folder)as tmp:
        dest=Path(tmp)
        rows,matches=generate()
        batches=sum(1+l.count(b';')for l in matches.splitlines())
        for k,b in zip(['rows.txt','matches.txt'],[rows,matches]):
            hashes[k]=digest(b);(dest/k).write_bytes(b)
        for name in modules:
            k=name+'.lean'
            hashes[k]=digest((D/k).read_bytes());shutil.copyfile(D/k,dest/k)
        w=lambda s:subprocess.check_output(['wslpath','-w',s],text=True).strip()
        cmd=['python.exe','-B',w(compiler),w(tool),w(tmp)]if native else [sys.executable,'-B',compiler,tool,tmp]
        run=json.loads(subprocess.check_output(cmd+modules,text=True))
    checks=dict(hashes=hashes,rows=448,strict=440,matchings=batches,generated_bytes=len(rows)+len(matches))
    cost=dict(cpu_s=round(time.process_time()-start+sum(s['cpu_s']for s in run.values()),3),
        wall_s=round(time.monotonic()-wall,3),maxLeanKiB=max(s['peak_KiB']for s in run.values()))
    receipt=D/'receipt.json'
    if args.record:receipt.write_text(json.dumps(dict(checked=checks,cost=cost,version=version,modules=run),indent=2)+'\n')
    else:assert checks==json.loads(receipt.read_text())['checked']
    print(checks['matchings'],cost,run['Matches71']['output'])
if __name__=='__main__':main()
