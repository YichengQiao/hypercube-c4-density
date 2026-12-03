"""Audit unfiltered 130-edge six-cube orbits using physical labelling."""
import argparse,gzip,hashlib,json,resource,struct,subprocess,tempfile,time
from collections import Counter
from pathlib import Path
D=Path(__file__).resolve().parent;J=D.parents[1]
def cpu():
    q=resource.getrusage(resource.RUSAGE_CHILDREN)
    return q.ru_utime+q.ru_stime+time.process_time()
def stage(src,dest):
    sha=hashlib.sha256();n=0;rows=0
    with gzip.open(src,'rb')as f,dest.open('wb')as w:
        while x:=f.read(1<<19):
            n+=len(x);sha.update(x);rows+=x.count(b'\n');w.write(x)
    return sha.hexdigest(),n,rows
def main(args):
    t=cpu();wall=time.monotonic()
    code=J/'phase72/mixed/audit.cpp'
    raw5=J/'phase63/nextfaces/high-five.json'
    old=J/'phase72/mixed/audit.json'
    src={str(f.relative_to(J)):hashlib.sha256(f.read_bytes()).hexdigest()for f in (code,raw5,old)}
    with tempfile.TemporaryDirectory()as tmp:
        root=Path(tmp);exe=root/'checker';bank=root/'bank'
        subprocess.run(['g++','-std=c++20','-march=native','-O3',code,'-o',exe],check=True)
        book=json.loads(raw5.read_bytes())
        bank.write_text(''.join(f'{k} {w%2**64} {w>>64} {n}\n' for k,w,n in book))
        print('compiler',cpu()-t,flush=True)
        for k in args.minima:
            start=cpu();clock=time.monotonic()
            raw,packed=root/'raw',root/'packed'
            hraw,size,rows=stage(args.inputs/f'w{k}.gz',raw)
            hv,vsize,_=stage(args.inputs/f'u{k}.gz',packed)
            spec=Counter()
            with packed.open('rb')as f:
                while s:=f.read(1<<18):
                    spec.update(tuple(sorted(a.bit_count()for a in v[:6]))for v in struct.iter_unpack('<8I',s))
            overlap=0
            for r in json.loads(old.read_bytes())['checked']['data'][str(k)]['spectra']:
                assert spec[tuple(r[:-1])]==r[-1];overlap+=r[-1]
            out=subprocess.check_output([exe,str(k),bank,packed,raw],timeout=150)
            hdr,*stab=[list(map(int,r.split()))for r in out.splitlines()]
            j,count,lines,nlab,mass,roots=hdr
            assert j==k and lines==rows and vsize==32*count and count==sum(spec.values())
            original=json.loads((D/f'{k}.json').read_text())['checked']
            assert original==dict(minimum=k,anchored=rows,representatives=count,
                labelled=nlab,input_hash=hraw,output_hash=hv,
                spectra={'-'.join(map(str,s)):n for s,n in spec.items()})
            ck=dict(src=src,raw_sha=hraw,packed_sha=hv,raw_bytes=size,k=k,classes=count,rooted=lines,labelled=nlab,anchor_mass=mass,distinct_lower=roots,stabilizers=stab,old_overlap=overlap,spectra=[list(s)+[n] for s,n in sorted(spec.items())])
            r=dict(checked=ck,cpu_s=cpu()-start,wall_s=time.monotonic()-clock,child_peak_kib=resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss)
            dest=D/f'audit{k}.json'
            if args.record:dest.write_text(json.dumps(r,indent=2)+'\n')
            else:assert json.loads(dest.read_text())['checked']==ck
            print(j,count,lines,nlab,mass,roots,overlap,r['cpu_s'],flush=True)
    print('total CPU',cpu()-t,'seconds elapsed',time.monotonic()-wall)
if __name__=='__main__':
    ap=argparse.ArgumentParser()
    ap.add_argument('--minima',type=int,choices=(18,19,20),nargs='+',default=[18,19,20])
    ap.add_argument('--inputs',type=Path,default=J.parent/'.publication-work')
    ap.add_argument('--record',action='store_true')
    main(ap.parse_args())
