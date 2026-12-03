import tempfile,subprocess,sys,gzip,json
from pathlib import Path
D=Path(__file__).resolve().parent;J=D.parents[1];S=J/'phase69/middle'
sys.path.insert(0,str(S))
from scan import cpu,inputs
def run():
    t=cpu()
    with tempfile.TemporaryDirectory() as temp:
        path=Path(temp)
        first=(S/'scan.cpp').read_text().replace('247','246').replace('1235','1230').replace('k=4;k<=8','k=6;k<=6').replace('k=4;k<=6','k=6;k<=6')
        c=path/'mask.cpp';c.write_text(first)
        def call(code,payload):
            subprocess.run(['g++','-O3','-std=c++20','-mbmi2',code,'-o',path/'run'],check=True)
            s=subprocess.run([path/'run'],input='\n'.join(payload)+'\n',capture_output=True,text=True,check=True)
            print(s.stderr,flush=True)
            return s.stdout.splitlines()
        high,_,_,caps,_=inputs();start=caps.read_text().strip()
        data=[start]+[str(len(high[n]))+' '+' '.join(map(str,high[n]))for n in (131,132)]
        src=call(c,data+['2','39 39 41 41 43 43','39 41 41 41 41 43'])
        print(len(src),cpu()-t,flush=True)
        inp=[start]
        for n in (131,132):
            book=json.loads(gzip.decompress((J/f'phase64/census/atlas{n}.json.gz').read_bytes()))['graphs']
            variants=set()
            for row in book:
                e=[w.bit_count() for w in row[:6]]
                for i,v in enumerate(e):
                    if v>=24:variants.add((0xffffffff^row[i],*(e[:i]+e[i+1:])))
            inp.append(str(len(variants)));inp.extend(' '.join(map(str,r)) for r in sorted(variants))
        ix=call(S/'quota.cpp',inp+[str(len(src))]+[r.split(' ',1)[1]for r in src])
        dst=[list(map(int,src[int(i)].split()))for i in ix]
        from collections import Counter
        print(len(dst),Counter(r[0]for r in dst),cpu()-t)
        import hashlib
        from terminal import classify
        rows=[[q,hex(h),*p]for q,h,*p in dst]
        terms=[classify(rows,i)for i in (0,1)]
        info=dict(n=len(src),kept=len(ix),predigest=hashlib.sha256('\n'.join(src).encode()).hexdigest(),rows=rows,terms=terms)
        f=D/'front.json.gz'
        data=json.loads(json.dumps(info))
        if '--record'in sys.argv:f.write_bytes(gzip.compress(json.dumps(dict(checked=data,cpu_s=round(cpu()-t,3)),separators=(',',':')).encode(),mtime=0))
        else:assert json.loads(gzip.decompress(f.read_bytes()))['checked']==data
if __name__=='__main__':run()

