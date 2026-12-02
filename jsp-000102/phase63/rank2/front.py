"""Enumerate exact-period representatives surviving every horizontal partition of dimension at most four."""
from count import maps,HERE
from pathlib import Path
import gzip,hashlib,json,resource,subprocess,sys,tempfile,time
def main(record,sample):
    start=time.monotonic();cpu=time.process_time()
    types=json.loads((HERE/'count.json').read_bytes())['checked']['classes']
    d2=json.loads((HERE/'sections.json').read_bytes())['checked']['rows']
    cap=(HERE.parent/'transfer/caps.txt').read_bytes()
    assert hashlib.sha256(cap).hexdigest()=='b6429abc60ae9e8d72cae126a2191ed8436fa2e4add2ce7015ccf70a4f0f888b'
    inp=[cap.decode().strip()]
    for k,r in enumerate(types):
        if sample and k!=3:continue
        ls,_,axes=maps(tuple(r['space']))
        inp.extend([str(k),' '.join(map(str,axes)),str(len(ls)),*[' '.join(map(str,L)) for L in ls]])
    with tempfile.TemporaryDirectory() as t:
        exe=Path(t)/'front'
        subprocess.run(['g++','-std=c++20','-O3','-mpopcnt',str(HERE/'front.cpp'),'-o',exe],check=True)
        lines=subprocess.check_output([exe],input=('\n'.join(inp)+'\n').encode()).splitlines()
    summary=[];remaining=[];sumlabels=[0,0,0];sumorbits=[0,0,0]
    for line in lines:
        code,*xs=line.split();idx,*v=map(int,xs);n=types[idx]['spaces']
        if code==b'R':
            w,weight=v;remaining.append([idx,hex(w),weight]);continue
        assert code==b'S' and v[1]==d2[idx]['passing_exact_per_space']
        counts=[v[j] for j in (0,2,4)];label=[n*v[j] for j in (1,3,5)]
        assert sum(r[2] for r in remaining if r[0]==idx)*n==label[2]
        summary.append([idx,counts,label])
        for j in range(3):sumlabels[j]+=label[j];sumorbits[j]+=counts[j]
    sel='sample' if sample else 'front'
    details=json.dumps(remaining,separators=(',',':')).encode()
    facts=dict(summary=summary,passing_orbits=sumorbits,passing_labelled=sumlabels,
               raw_representative_sha256=hashlib.sha256(details).hexdigest())
    costs=resource.getrusage(resource.RUSAGE_CHILDREN)
    dest=HERE/(sel+'.json');archive=HERE/(sel+'.json.gz')
    if record:
        archive.write_bytes(gzip.compress(details,mtime=0));dest.write_text(json.dumps(dict(
            checked=facts,cpu=round(time.process_time()-cpu+costs.ru_utime+costs.ru_stime,3),
            elapsed=round(time.monotonic()-start,3),peak_KiB=costs.ru_maxrss),indent=1)+'\n')
    else:assert json.loads(dest.read_bytes())['checked']==facts and gzip.decompress(archive.read_bytes())==details
    print(facts['passing_orbits'],facts['passing_labelled'],round(time.monotonic()-start,3))
if __name__=='__main__':main('--record' in sys.argv,'--sample' in sys.argv)
