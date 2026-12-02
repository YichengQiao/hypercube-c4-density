"""Full B5 canonicalization of all five-cells in the verified rank-two frontier."""
from collections import Counter,defaultdict
from pathlib import Path
import gzip,hashlib,json,resource,subprocess,tempfile,time,sys
P=Path(__file__).resolve().parent;R=P.parent/'rank2'
def task(record):
    st=time.monotonic();cpu=time.process_time()
    groups=json.loads((R/'count.json').read_bytes())['checked']['classes']
    source=gzip.decompress((R/'dual-open.json.gz').read_bytes());rows=json.loads(source)
    assert len(rows)==3731
    cap=(P.parent/'transfer/caps.txt').read_bytes()
    assert hashlib.sha256(cap).hexdigest()=='b6429abc60ae9e8d72cae126a2191ed8436fa2e4add2ce7015ccf70a4f0f888b'
    veto=[w for f in ('price10-0-12.json','price10-12-179.json') for w,n,k,res in json.loads((R/f).read_bytes())['rows'] if res[0]=='NONE']
    assert len(veto)==119
    input=[cap.decode(),str(len(veto)),' '.join(map(str,veto))]
    for i,r in enumerate(groups):
        selected=[int(w,16) for cls,w,n in rows if cls==i]
        input.extend([str(i),' '.join(map(str,r['physical_axes'])),str(len(selected)),' '.join(map(str,selected))])
    with tempfile.TemporaryDirectory() as t:
        d=Path(t);top=(R/'five.cpp').read_text();assert top.count('int main(){')==1
        top=top.split('int main(){')[0]
        (d/'build.cpp').write_text(top+'\n'+(P/'chart.cpp').read_text())
        flags=Path('/proc/cpuinfo').read_text().split() if Path('/proc/cpuinfo').is_file() else []
        subprocess.run(['g++','-std=c++20','-O3',*['-m'+s for s in ['bmi2','popcnt'] if s in flags],'-DPHYSICAL_DIRECTION_INTEGERS','-I',str(R),str(d/'build.cpp'),'-o',str(d/'run')],check=True)
        result=subprocess.check_output([d/'run'],input=('\n'.join(input)+'\n').encode()).splitlines()
    caps={};charts=[]
    for l in result:
        tag,*v=l.split()
        if tag==b'P':
            m,u=map(int,v);caps[m]=u
        else:
            assert tag==b'R';i,m,*shapes=map(int,v)
            assert [i,hex(m)]==rows[len(charts)][:2] and len(shapes)==84
            charts.append(shapes)
    used=set().union(*(set(s) for s in charts));caps={m:caps[m] for m in sorted(used)}
    req=defaultdict(dict);freq=Counter()
    for j,types in enumerate(charts):
        freq.update(types)
        for k in range(0,84,4):
            four=types[k:k+4];slack=sum(caps[m] for m in four)-424;assert slack>0
            for m,n in Counter(four).items():
                threshold=caps[m]+1-(slack+n-1)//n
                old=req[m].get(j,0);req[m][j]=max(old,threshold)
    results=[]
    for m,rr in req.items():
        thresholds=Counter(rr.values())
        for k in sorted(thresholds,reverse=True):
            if not 105<=k<=112:continue
            keys=[i for i,t in rr.items() if t>=k]
            weight=sum(groups[rows[j][0]]['spaces']*rows[j][2] for j in keys)
            results.append([m,k,len(keys),weight,freq[m],caps[m]])
    results.sort(key=lambda row:(-row[2],-row[1],-row[3],row[0]))
    words=json.dumps(dict(prices=caps,charts=charts),separators=(',',':')).encode()
    meta=dict(orbit_count=len(rows),num_five_cells=84*len(rows),shape_count=len(caps),by_holes=sorted(Counter(m.bit_count() for m in used).items()),
              frontier_sha256=hashlib.sha256(source).hexdigest(),raw_shape_sha256=hashlib.sha256(words).hexdigest(),top=results[:100])
    ranked=json.dumps(results,separators=(',',':')).encode();file=P/'extraction.json'
    if record:
        (P/'charts.json.gz').write_bytes(gzip.compress(words,mtime=0));(P/'ranked.json.gz').write_bytes(gzip.compress(ranked,mtime=0))
        u=resource.getrusage(resource.RUSAGE_CHILDREN)
        file.write_text(json.dumps(dict(checked=meta,cpu=round(time.process_time()-cpu+u.ru_utime+u.ru_stime,3),
               wall=round(time.monotonic()-st,3),peak_KiB=max(u.ru_maxrss,resource.getrusage(resource.RUSAGE_SELF).ru_maxrss)),indent=1)+'\n')
    else:
        assert gzip.decompress((P/'charts.json.gz').read_bytes())==words and gzip.decompress((P/'ranked.json.gz').read_bytes())==ranked
        assert json.loads(file.read_bytes())['checked']==json.loads(json.dumps(meta))
    print(len(used),meta['by_holes'],results[:6],round(time.monotonic()-st,3))
if __name__=='__main__':task('--record' in sys.argv)
