"""Projection and simultaneous quota sieve for the 4+8 shore."""
from pathlib import Path
import sys,json,gzip,hashlib,subprocess,tempfile
D=Path(__file__).resolve().parent;J=D.parents[1];S=J/'phase69/middle'
sys.path.insert(0,str(S))
from scan import inputs,cpu
def read(file):return json.loads(gzip.decompress(file.read_bytes()))
def sha(data):return hashlib.sha256(data).hexdigest()
def encode(obj):return json.dumps(obj,separators=(',',':')).encode()
def verify(path,ck,seconds,record):
    if record:path.write_bytes(gzip.compress(encode(dict(checked=ck,cpu_s=round(seconds,3))),mtime=0))
    else:assert read(path)['checked']==json.loads(encode(ck))
def run(record):
    clock=cpu();high,_,_,caps,_=inputs()
    hist=read(J/'phase70/adj/far4.json.gz')['checked']['hist']
    extra=[str(len(high[n]))+' '+' '.join(map(str,high[n])) for n in (131,132)]
    qextra=[]
    for n in (131,132):
        chars=set()
        for row in read(J/f'phase64/census/atlas{n}.json.gz')['graphs']:
            p=[v.bit_count()for v in row[:6]]
            for j,q in enumerate(p):
                if q>=24:chars.add((0xffffffff^row[j],*(p[:j]+p[j+1:])))
        qextra.extend([str(len(chars))]+[' '.join(map(str,v))for v in sorted(chars)])
    with tempfile.TemporaryDirectory()as t:
        path=Path(t)
        src=(S/'scan.cpp').read_text().replace('247','246').replace('1235','1230').replace('k=4;k<=8;k++','k=4;k<=8;k+=4').replace('k=4;k<=6;k++','k=4;k<=4;k++')
        code=path/'first.cpp';code.write_text(src)
        for m,f in ((code,'first'),(S/'quota.cpp','quota')):
            subprocess.run(['g++','-O3','-march=native','-std=c++20',m,'-o',path/f],check=True)
        def invoke(extras,fn,rows):
            data=caps.read_bytes()+('\n'+'\n'.join(extras)+'\n'+str(len(rows))+'\n'+'\n'.join(rows)+'\n').encode()
            a=subprocess.run([path/fn],input=data,capture_output=True,check=True)
            return a.stdout.decode().splitlines(),a.stderr.decode().splitlines()
        for p in (39,40,41,42):
            spectra=[q for q,_ in hist if q[0]==p]
            src,st1=invoke(extra,'first',[' '.join(map(str,v))for v in spectra])
            ids,st2=invoke(qextra,'quota',[v.split(' ',1)[1]for v in src])
            dst=[[int(x)for x in src[int(i)].split()]for i in ids]
            assert all(r[1].bit_count()==12 and (r[1]&0xffffffff).bit_count()==4 and r[-1]==p and sorted(r[2:-1])==spectra[r[0]][1:]for r in dst)
            ck=dict(spectra=spectra,before=len(src),stats=st1+st2,rows=dst)
            cost=cpu()-clock;verify(D/f'scan{p}.json.gz',ck,cost,record)
            print(p,len(src),len(dst),round(cost,3),flush=True);clock=cpu()
if __name__=='__main__':run('--record'in sys.argv)
