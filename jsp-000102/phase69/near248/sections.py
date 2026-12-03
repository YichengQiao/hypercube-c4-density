"""All 12-hole, 248-edge horizontal Q7 sections, before physical realization."""
import argparse,collections,gzip,hashlib,itertools,json,resource,subprocess,tempfile,time
from pathlib import Path
P=Path(__file__).resolve().parent;J=P.parents[1];BASE=J/'phase68/joint/boards.cpp'
def swap(s,old,new):
    assert s.count(old)==1,old
    return s.replace(old,new)
def main():
    ap=argparse.ArgumentParser();ap.add_argument('--count',action='store_true');ap.add_argument('--record',action='store_true');a=ap.parse_args()
    spectra=[v for v in itertools.combinations_with_replacement(range(40,45),6) if sum(v)==248]
    s=BASE.read_text()
    for old,new in [('db[8]','db[9]'),('k<=7;k++','k<=8;k++'),('for(int k:{4,5})','for(int k:{4,5,6})'),('for(auto b:db[11-k])','for(auto b:db[12-k])'),('if(C<205)','if(C<207)'),
       ('int cap=std::min({s/4,80+5*k,(k<=6?98:100)+k});','const int lim[]={80,85,90,95,100,101,104,107,108}; int cap=std::min(s/4,lim[k]);'),
       ('if((k==4&&cap>=98)||(k==5&&cap>=101)||(k==6&&cap>=103)||(k==7&&cap>=105))','if(cap>=lim[k]-1)'),
       ('count++;','printf("S %d %u %d\\n",k,a.bits,a.cap);count++;'+(' continue;' if a.count else '')),
       (' int count=0;',' for(int k=4;k<=8;k++)for(int c=99;c<=108;c++){int n=0;for(auto b:db[k])n+=b.cap==c;if(n)printf("H %d %d %d\\n",k,c,n);} int count=0;')]:
        s=swap(s,old,new)
    def cpu():
        r=resource.getrusage(resource.RUSAGE_CHILDREN);return time.process_time()+r.ru_utime+r.ru_stime
    st=cpu();t=time.monotonic()
    prices=(J/'phase63/transfer/caps.txt').read_bytes()
    raw=prices+b'\n'+str(len(spectra)).encode()+b'\n'+''.join(' '.join(map(str,v))+'\n' for v in spectra).encode()
    with tempfile.TemporaryDirectory() as tmp:
        tmp=Path(tmp);(tmp/'m.cpp').write_text(s);exe=tmp/'m'
        subprocess.run(['g++','-O3','-mbmi2','-std=c++20',tmp/'m.cpp','-o',exe],check=True)
        run=subprocess.run([exe],input=raw,capture_output=True,check=True)
    lines=run.stdout.decode().splitlines();records=[[int(i),h,*map(int,q)] for i,h,*q in (r.split() for r in run.stderr.decode().splitlines())]
    small=collections.Counter((int(k),int(c)) for r in lines if r.startswith('S ') for _,k,h,c in [r.split()])
    counts=[list(map(int,r.split()[1:])) for r in lines if r.startswith('H ')]
    sizes={m:sum(n*z for (k,c),n in small.items() for l,v,z in counts if k+l==12 and c+v>=248-m) for m in (40,41)}
    summary=[[list(v),*map(int,r.split())] for v,r in zip(spectra,lines[-len(spectra):])]
    data=dict(costs=counts,small=[[k,c,n] for (k,c),n in sorted(small.items())],sizes=sizes,summary=summary,rows=records,input_sha=hashlib.sha256(prices).hexdigest(),cpp_sha=hashlib.sha256(s.encode()).hexdigest())
    data=json.loads(json.dumps(data));usage=dict(cpu=round(cpu()-st,3),wall=round(time.monotonic()-t,3),peak_kib=resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss)
    f=P/('estimate.json.gz' if a.count else 'sections.json.gz')
    if a.record:f.write_bytes(gzip.compress(json.dumps(dict(checked=data,usage=usage),separators=(',',':')).encode(),mtime=0))
    else:assert json.loads(gzip.decompress(f.read_bytes()))['checked']==data
    print('sizes per least column',sizes,'number of spectra',len(spectra),'labels',len(records),'by spectrum',[(s[0],s[4]) for s in summary],usage)
if __name__=='__main__':main()

