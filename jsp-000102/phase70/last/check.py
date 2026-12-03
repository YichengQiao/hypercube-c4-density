"""Test the marked 132-edge room against every saturated opposite sheet."""
import argparse,collections,json,subprocess,gzip,time,resource,tempfile,hashlib,sys
from pathlib import Path
D=Path(__file__).resolve().parent;J=D.parents[1]
def sha(b):return hashlib.sha256(b).hexdigest()
def read(f):return json.loads(gzip.decompress(f.read_bytes()))
sys.path.insert(0,str(J/'phase69/near248'))
from physical import graph as decode
def remove(x,d):return (x % (1<<d)) | ((x>>(d+1))<<d)
def near(z,with_join=False):
    upper=J/'phase69/near248'
    words=read(upper/'catalogue.json.gz')['checked']['representatives']
    classes=read(upper/'classes.json.gz')
    out=[]
    for chart,(k,w,v) in enumerate(words):
        h,t,_=classes[k]
        g=decode(int(h,16),int(w,16))
        for bit in range(6):
            if t[bit]!=z:continue
            for side in range(2):
                row=[chart,bit,side];sheet=[[0]*6 for _ in range(2)];join=[0,0]
                for a,b in g:
                    i=(a^b).bit_length()-1
                    if i==bit:
                        join[a>>6]|=1<<remove(a%64,bit)
                        continue
                    d=i-int(i>bit);j=int((a>>bit&1)!=side)
                    sheet[j][d]|=1<<remove(remove(a,bit),d)
                out.append(row+sheet[0]+sheet[1]+(join if with_join else []))
    return out
def prepare():
    p=J/'phase64/census/atlas132.json.gz';q=J/'phase63/nextfaces/high-five.json'
    src=read(p)['graphs']
    roots=[(i,d,*r[:6])for i,r in enumerate(src)for d,x in enumerate(r[:6])if x.bit_count()==25]
    sat=[[(z>>(i*16))%65536 for i in range(5)] for n,z,m in json.loads(q.read_bytes()) if n==56]
    assert len(roots)==4 and len(sat)==11
    rows=[*roots,*sat,*near(42)]
    text=''.join(' '.join(map(str,row))+'\n' for row in rows)
    return text,dict(sources={r.name:sha(r.read_bytes())for r in(p,q)})
def main():
    ap=argparse.ArgumentParser();ap.add_argument('--record',action='store_true');args=ap.parse_args()
    wall=time.monotonic();start=time.process_time()
    text,data=prepare()
    with tempfile.TemporaryDirectory() as tmp:
        run=Path(tmp)/'compat'
        subprocess.run(['g++','-std=c++20','-O3','-march=native',D/'compat.cpp','-o',run],check=True)
        lines=subprocess.check_output([run],input=text,text=True).splitlines()
    data['lines']=lines
    usage=resource.getrusage(resource.RUSAGE_CHILDREN)
    sec=round(time.process_time()-start+usage.ru_utime+usage.ru_stime,3)
    r=dict(checked=data,cpu_s=sec,wall_s=round(time.monotonic()-wall,3),peak_child_kib=usage.ru_maxrss)
    rec=D/'check.json'
    if args.record:rec.write_text(json.dumps(r,indent=2)+'\n')
    else:assert data==json.loads(rec.read_bytes())['checked']
    print(data['lines'][:16],sec)
if __name__=='__main__':main()

