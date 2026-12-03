"""Independent catalogue and per-orbit mass checks, with duplicate detection."""
import hashlib,gzip,json,itertools,tempfile,subprocess,sys,struct,time,resource,argparse
from collections import Counter
from pathlib import Path
D=Path(__file__).resolve().parent;J=D.parents[1]
def sha(b):return hashlib.sha256(b).hexdigest()
def cpu():
    q=resource.getrusage(resource.RUSAGE_CHILDREN)
    return q.ru_utime+q.ru_stime+time.process_time()
def decode(p):return json.loads(gzip.decompress((J/p).read_bytes()))
def spec():
    classes=decode('phase69/near248/classes.json.gz')
    graph=decode('phase69/near248/catalogue.json.gz')['checked']['representatives']
    x=set()
    for i,word,_ in graph:
        raw=int(word,16);q=[0]*6
        for v in range(64):
            for d in range(6):
                if not v>>d&1:
                    q[d]+=(raw&3).bit_count()
                    raw>>=2
        assert not raw and q==classes[i][1] and sum(q)==248
        x.add(tuple(sorted(q)))
    y={tuple(sorted(k.bit_count()for k in row[:6]))for row in decode('phase64/census/atlas132.json.gz')['graphs']}
    return {tuple(sorted(85-i-j for i,j in zip(a,b)))for v in x for w in y for a in itertools.permutations(v) for b in [w]}
def main(opt):
    t=cpu();clock=time.monotonic();allowed=spec();outs={};metrics={}
    src=D/'audit.cpp'
    book=json.loads((J/'phase63/nextfaces/high-five.json').read_bytes())
    with tempfile.TemporaryDirectory()as td:
        p=Path(td);exe=p/'audit'
        subprocess.run(['g++','-O3','-march=native','-std=c++20',src,'-o',exe],check=True)
        (p/'bank').write_text(''.join(f'{k} {w%2**64} {w>>64} {n}\n' for k,w,n in book))
        for z in opt.minima:
            assert z in (18,19,20)
            s=cpu()
            raw=gzip.decompress((opt.inputs/f'r{z}.gz').read_bytes());vt=gzip.decompress((opt.inputs/f'v{z}.gz').read_bytes())
            (p/'r').write_bytes(raw);(p/'v').write_bytes(vt)
            q=Counter(tuple(sorted(x.bit_count()for x in r[:6]))for r in struct.iter_unpack('<8I',vt))
            assert set(q)<=allowed
            q=[list(t)+[q[t]] for t in sorted(allowed)if t[0]==z]
            result=subprocess.check_output([exe,str(z),p/'bank',p/'v',p/'r'],timeout=75)
            hdr,*autos=[list(map(int,row.split()))for row in result.splitlines()]
            k,classes,rows,labelled,mass,rootcount=hdr
            assert k==z and 32*classes==len(vt) and rows==raw.count(b'\n')
            outs[str(z)]=dict(raw_sha=sha(raw),packed_sha=sha(vt),orbits=classes,rows=rows,
              labelled=labelled,anchored_isometries=mass,distinct_lower=rootcount,spectra=q,stabilizers=autos)
            metrics[str(z)]=cpu()-s
            print(hdr,round(cpu()-s,3),flush=True)
    metrics.update(total_cpu_s=cpu()-t,wall_s=time.monotonic()-clock,max_child_kib=resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss)
    srcs=['phase63/nextfaces/high-five.json','phase69/near248/classes.json.gz','phase69/near248/catalogue.json.gz','phase64/census/atlas132.json.gz','phase72/mixed/audit.cpp','phase72/mixed/audit.py']
    checked=dict(inputs={f:sha((J/f).read_bytes())for f in srcs},data=outs)
    log=D/'audit.json'
    if opt.record:
        assert set(opt.minima)=={18,19,20}
        log.write_text(json.dumps(dict(checked=checked,metrics=metrics),indent=2)+'\n')
    elif log.exists():
        saved=json.loads(log.read_bytes())['checked']
        assert checked['inputs']==saved['inputs']
        for k,v in checked['data'].items():assert v==saved['data'][k]
    print(metrics)
if __name__=='__main__':
    ap=argparse.ArgumentParser();ap.add_argument('--inputs',type=Path,default=J.parent/'.publication-work')
    ap.add_argument('--record',action='store_true');ap.add_argument('--minima',type=int,nargs='+',default=[18,19,20])
    main(ap.parse_args())
