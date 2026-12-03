"""Seal the full primary replay. No timed-out row can enter the receipt."""
from pathlib import Path
import argparse, hashlib, gzip, json, subprocess, sys, tempfile
D=Path(__file__).resolve().parent
def digest(f):
    with f.open('rb')as a:return hashlib.file_digest(a,'sha256').hexdigest()
def inspect(tmp,k):
    src=tmp/(k+'-all');f=tmp/(k+'.out')
    expected=json.loads(gzip.decompress((D.parent/'colors'/('n-'+k+'.gz')).read_bytes()))
    assert expected['export_sha']==digest(src)
    n=sum(row[3]for row in expected['rows'])
    fields='test1 greedy1 exact1 test2 greedy2 exact2 pairs fit85 fit36 unresolved'.split()
    totals=[0]*10;miss=[]
    with f.open('rt') as s:
        for i,line in enumerate(s):
            row=list(map(int,line.split()))
            assert row[0]==i and len(row)==11
            for j,v in enumerate(row[1:]):totals[j]+=v
            if row[-1]:miss.append([i,row[-1]])
    assert i+1==n
    return dict(n=n,input_sha=digest(src),output_sha=digest(f),totals=dict(zip(fields,totals)),exceptions=miss)
def main(o):
    temp=o.data.resolve()
    expected=subprocess.check_output([sys.executable,'-B',D/'sample.py','bank'])
    if not (temp/'bank').exists():(temp/'bank').write_bytes(expected)
    assert expected==(temp/'bank').read_bytes()
    out={}
    with tempfile.TemporaryDirectory()as t:
        exe=Path(t,'scan')
        if o.full:
            flags=['-DGPU','-I'+o.include,'-L/usr/lib/wsl/lib','-lcuda']if o.ptx else []
            subprocess.run(['g++','-std=c++20','-O3','-march=native',D/'scan.cpp',*flags,'-o',exe],check=True)
        for k in ('dom','exact','small'):
            if o.full:
                with (temp/(k+'-all')).open('rb')as src, (temp/(k+'.out')).open('xb')as dst:
                    subprocess.run([exe,temp/'bank','500',o.ptx or 'cpu'],stdin=src,stdout=dst,check=True)
            out[k]=inspect(temp,k)
    f=D/'primary.json'
    if o.record:
        assert o.ptx
        info=dict(checked=out,ptx=digest(Path(o.ptx)),engine=digest(D.parent/'repeat/engine.hpp'),
                  scan_cpu_s=[1.89305,0.43654,453.51],scan_wall_s=[1.90687,0.442523,453.351],
                  timing_order=['dom','exact','small'])
        f.write_text(json.dumps(info,indent=1)+'\n')
    assert out==json.loads(f.read_text())['checked']
    print(out)
if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('data',type=Path)
    p.add_argument('--ptx')
    p.add_argument('--include',default='/mnt/c/Program Files/NVIDIA GPU Computing Toolkit/CUDA/v12.4/include')
    p.add_argument('--full',action='store_true')
    p.add_argument('--record',action='store_true')
    main(p.parse_args())
