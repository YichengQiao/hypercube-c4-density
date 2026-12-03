"""Sequential clean Lean builds with per-module metering (Linux/Windows)."""
from pathlib import Path
import argparse,sys,json,shutil,hashlib,gzip,subprocess
D=Path(__file__).resolve().parent
sys.path.insert(0,str(D.parents[1]/'phase68/h11sat'))
from compile import run
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def go(opt):
    wd=opt.workdir.resolve();exe=opt.lean.resolve()
    platform=subprocess.check_output([exe,'--version'],text=True).strip()
    assert '4.19.0,'in platform and '6caaee842e94'in platform
    meta=json.loads((wd/'manifest.json').read_text())
    log=wd/'built.json'
    stats=json.loads(log.read_text()) if log.exists()else {}
    def build(module):
        assert sum(v['cpu_s']for v in stats.values())+meta['prep_cpu_s']<opt.budget
        if module in stats:
            assert stats[module]['source']==sha(wd/(module+'.lean')) and stats[module]['object']==sha(wd/(module+'.olean'))
        else:
            stats.update(run(str(exe),wd,[module]))
            stats[module].update(source=sha(wd/(module+'.lean')),object=sha(wd/(module+'.olean')))
            log.write_text(json.dumps(stats))
            print(module,stats[module]['cpu_s'],round(meta['prep_cpu_s']+sum(v['cpu_s']for v in stats.values()),2),flush=True)
    for name,h in meta['files'].items():assert sha(wd/name)==h
    for m in meta['mods']:build(m)
    if opt.base:return
    for m in ['Odd72','Sharp72','Result72']:
        f=m+'.lean';shutil.copyfile(D/f,wd/f);meta['files'][f]=sha(wd/f);build(m)
    ck=dict(files=meta['files'],alt_sha256=sha(D/'full-alt.json.gz'),projection=sha(D/'projection.json.gz'),
            outputs={k:s['output']for k,s in stats.items()if s['output']})
    path=D/'full-lean.json.gz'
    result=dict(checked=ck,platform=platform,prep_cpu_s=meta['prep_cpu_s'],prep_wall_s=meta['prep_wall_s'],
       lean_cpu_s=sum(s['cpu_s']for s in stats.values()),lean_wall_s=sum(s['wall_s']for s in stats.values()),
       max_lean_kib=max(s['peak_KiB'] for s in stats.values()),metrics=stats)
    if opt.record:path.write_bytes(gzip.compress(json.dumps(result,separators=(',',':')).encode(),mtime=0))
    else:assert json.loads(gzip.decompress(path.read_bytes()))['checked']==ck
    print({k:v for k,v in result.items()if k not in ('metrics','checked')})
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('workdir',type=Path);p.add_argument('--lean',type=Path,required=True)
    p.add_argument('--base',action='store_true');p.add_argument('--record',action='store_true')
    p.add_argument('--budget',type=float,default=float('inf'))
    go(p.parse_args())
