"""Small-cube census for 130 edges with minimum column <=20."""
import argparse,json,sys,itertools,subprocess,tempfile,resource,time,gzip,hashlib
from pathlib import Path
D=Path(__file__).resolve().parent
J=D.parents[1]
sys.path.insert(0,str(D.parent/'highnew'))
from input import near, charts
def allowed():
    xs={tuple(sorted(row[1])) for row in near()}
    ys={tuple(sorted(x.bit_count()for x in s))for s in charts(132)}
    return sorted({tuple(sorted(85-i-j for i,j in zip(x,v)))for x in xs for y in ys for v in set(itertools.permutations(y))})
def cpu():
    r=resource.getrusage(resource.RUSAGE_CHILDREN)
    return time.process_time()+r.ru_utime+r.ru_stime
def main(o):
    t=cpu()
    cat=json.loads((J/"phase63/nextfaces/high-five.json").read_bytes())
    inp="".join(f"{k} {w%2**64} {w>>64} {s}\n"for k,w,s in cat).encode()
    ref=J/'phase64/census/six.cpp'
    text=ref.read_text().replace('target==131||target==132','target==130')
    specs=[u for u in allowed() if o.lo<=u[0]<=o.hi]
    store=','.join('{'+','.join(map(str,u[1:]))+'}' for u in specs)
    gate='''Sig q={};for(int i=0;i<5;i++)q[i]=A.dirs[i]+spec[i];
      std::sort(q.begin(),q.end());if(!v.count(q))continue;'''
    text=text.replace('if(ok)for(auto&B:layers)',gate+'if(ok)for(auto&B:layers)')
    text=text.replace('roots[54]=roots54(g);', 'std::set<Sig> v={'+store+'};'+('roots[54]=roots54(g);'if o.hi>=20 else ''))
    text=text.replace('join>target/6',f'join>{o.hi}||join<{o.lo}')
    row={}
    with tempfile.TemporaryDirectory()as d:
        exe=Path(d)/'six'
        subprocess.run(['g++','-std=c++20','-O3','-march=native','-I'+str(ref.parent),'-x','c++','-','-o',exe],input=text.encode(),check=True)
        with tempfile.TemporaryFile()as sink:
            r=subprocess.run([exe,'130',str(o.stride),str(o.stride>1 and 1 or 0)],input=inp,stdout=sink,stderr=subprocess.PIPE,check=True)
            print(r.stderr.decode(),cpu()-t,flush=True)
            if o.stride==1:
                sink.seek(0)
                data=sink.read()
                assert len(data.splitlines())==sum(int(s.split()[6])for s in r.stderr.decode().splitlines()if s.startswith('case'))
                print(hashlib.sha256(data).hexdigest(),len(data))
                if o.output:o.output.write_bytes(gzip.compress(data,mtime=0,compresslevel=1))
if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('--stride',type=int,default=100)
    p.add_argument('--lo',type=int,default=18)
    p.add_argument('--hi',type=int,default=20)
    p.add_argument('--output',type=Path)
    o=p.parse_args()
    assert 18<=o.lo<=o.hi<=21
    main(o)
