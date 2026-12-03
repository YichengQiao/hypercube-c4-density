"""Full 53+56 over minimum horizontal direction 21, three A-compatible spectra."""
import argparse,subprocess,gzip,json,hashlib,resource,time,tempfile,sys,re
from pathlib import Path
D=Path(__file__).resolve().parent;J=D.parents[1]
def cpu():
    u=resource.getrusage(resource.RUSAGE_CHILDREN)
    return time.process_time()+u.ru_utime+u.ru_stime
def inp():
    return ''.join(f'{k} {w%2**64} {w>>64} {s}\n'for k,w,s in json.loads((J/'phase63/nextfaces/high-five.json').read_bytes())if k==56).encode()
def code():
    src=J/'phase64/census/six.cpp'
    s=src.read_text().replace('target==131||target==132','target==130')
    # Q4>=19 : the minimum direction has <=floor(e/4), so both sheets have >=6
    # and the larger >=8 (at e=19 the other 3 axes have >=15).
    s=s.replace('r3,b3,20','r3,b3,19').replace('r4.size()==4651','r4.size()>=4651')
    s=s.replace('54','53').replace('a<=56;a++','a<=53;a++').replace('b=a;b<=56','b=56;b<=56')
    s=s.replace('if(ok)for(auto&B:layers)','''Sig w={};for(int d=0;d<5;d++)w[d]=A.dirs[d]+spec[d];std::sort(w.begin(),w.end());
                if(w!=Sig{21,21,21,23,23}&&w!=Sig{21,21,21,21,25}&&w!=Sig{21,22,22,22,22})continue;
                if(ok)for(auto&B:layers)''')
    s=s.replace('Sig dirs{};', 'Sig dirs{};uint16_t pack[5]={};')
    s=s.replace('++a.dirs[i/16];','++a.dirs[i/16];a.pack[i/16]|=1u<<(p>>1);')
    s=s.replace('struct Walk{', (D/'fast.h').read_text()+'\nstruct Walk{')
    s=s.replace('++pairs;Adj', '++pairs;if(lower(a,b))return;Adj')
    return s
def run(args):
    start=cpu();s=code();data=inp()
    with tempfile.TemporaryDirectory()as td:
        exe=Path(td)/'run'
        subprocess.run(['g++','-std=c++20','-O3','-march=native','-I'+str(J/'phase64/census'),'-x','c++','-','-o',exe],input=s.encode(),check=True)
        r=subprocess.run([exe,'130',str(args.stride),str(int(args.stride>1))],input=data,capture_output=True,timeout=args.time,check=True)
        print(r.stderr.decode(),len(r.stdout),cpu()-start,flush=True)
        if args.stride==1:
            raw=r.stdout;info=dict(stats=r.stderr.decode().split()[:-1],sha=hashlib.sha256(raw).hexdigest(),rows=raw.count(b'\n'))
            if args.out:args.out.write_bytes(gzip.compress(raw,compresslevel=2,mtime=0))
            record=dict(checked=info,cpu_s=round(cpu()-start,3),peak_kib=resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss)
            if args.record:(D/'layers.json').write_text(json.dumps(record,indent=1)+'\n')
            else:assert json.loads((D/'layers.json').read_bytes())['checked']==info
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--stride',type=int,default=1)
    p.add_argument('--time',type=int,default=None);p.add_argument('--out',type=Path)
    p.add_argument('--record',action='store_true');run(p.parse_args())


