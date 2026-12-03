"""Generate the two-half analysis as a checked specialization of the 11-hole enumerator."""
import argparse, collections, gzip, hashlib, itertools, json, resource, subprocess, tempfile, time
from pathlib import Path
D=Path(__file__).resolve().parent
J=D.parents[1]
def patch(s,old,new):
    assert s.count(old)==1,old
    return s.replace(old,new)
def source(count):
    s=(D.parent/'joint/boards.cpp').read_text()
    s=patch(s,'db[8]','db[9]')
    s=patch(s,'k<=7;k++','k<=8;k++')
    s=patch(s,'int cap=std::min({s/4,80+5*k,(k<=6?98:100)+k});','const int limits[]={80,85,90,95,100,101,104,107,108}; int cap=std::min(s/4,limits[k]);')
    s=patch(s,'if((k==4&&cap>=98)||(k==5&&cap>=101)||(k==6&&cap>=103)||(k==7&&cap>=105))','if(cap==limits[k])')
    s=patch(s,'for(int k:{4,5})','for(int k:{4,5,6})')
    s=patch(s,'for(auto b:db[11-k])','for(auto b:db[12-k])')
    s=patch(s,'if(C<205)','if(C<208)')
    s=patch(s,'count++;', 'count++;' + (' continue;' if count else ''))
    s=patch(s,'   }'+'\n }\n printf("small_representatives', '   }\n    printf("HALVES %d %zu %zu %zu\\n",k,db[k].size(),seen.size(),db[12-k].size());\n }\n printf("small_representatives')
    s=patch(s,'count++;', 'printf("R %d %u\\n",k,a.bits);count++;')
    return s
def cpu():
    r=resource.getrusage(resource.RUSAGE_CHILDREN);return time.process_time()+r.ru_utime+r.ru_stime
def main():
    ap=argparse.ArgumentParser();ap.add_argument('--count',action='store_true');ap.add_argument('--record',action='store_true');a=ap.parse_args()
    spectra=[v for v in itertools.combinations_with_replacement(range(41,45),6) if sum(v)==249];assert len(spectra)==3
    t=time.monotonic(); c=cpu()
    caps=(J/'phase63/transfer/caps.txt').read_bytes(); code=source(a.count)
    data=caps+b'\n3\n'+''.join(' '.join(map(str,v))+'\n' for v in spectra).encode()
    with tempfile.TemporaryDirectory() as td:
        td=Path(td);(td/'b.cpp').write_text(code)
        subprocess.run(['g++','-std=c++20','-O3','-mbmi2',td/'b.cpp','-o',td/'b'],check=True)
        result=subprocess.run([td/'b'],input=data,capture_output=True,check=True)
    lines=result.stdout.decode().splitlines()
    reps=collections.Counter(int(r.split()[1]) for r in lines if r.startswith('R '))
    scalar=[list(map(int,r.split()[1:])) for r in lines if r.startswith('HALVES ')]
    halves=[[k,num,reps[k],nfar,reps[k]*nfar] for k,num,seen,nfar in scalar if num==seen];assert len(halves)==3
    rows=[[int(i),H,*map(int,v)] for r in result.stderr.decode().splitlines() for i,H,*v in [r.split()]]
    assert all(int(H).bit_count()==12 and list(spectra[i])==sorted(v) for i,H,*v in rows)
    f=D/('estimate.json' if a.count else 'full.json.gz')
    stats=dict(halves=halves,spectra=list(map(list,spectra)),codesha=hashlib.sha256(code.encode()).hexdigest(),
       pricesha=hashlib.sha256(caps).hexdigest(),summary=lines[-3:],rows=rows)
    usage=dict(cpu_seconds=round(cpu()-c,3),wall_seconds=round(time.monotonic()-t,3),peak_kib=resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss)
    if a.record:
        raw=json.dumps(dict(checked=stats,usage=usage),separators=(',',':')).encode()
        f.write_bytes(raw if a.count else gzip.compress(raw,mtime=0))
    else:
        raw=f.read_bytes();assert json.loads(raw if a.count else gzip.decompress(raw))['checked']==stats
    print(halves,len(rows),lines[-3:],usage)
if __name__=='__main__':main()

