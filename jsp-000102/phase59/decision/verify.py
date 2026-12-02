"""Standalone clean replay. This file lives at the root of the released archive."""
from collections import Counter,defaultdict
from itertools import combinations
from pathlib import Path
import gzip,json,resource,subprocess,tempfile,time
from encoder import ALL,BOOK_SHA,DATA,HERE,IDS,NEW,WORD_SHA,formula,physical,review,sha
from canonical_key import key

def edge(x,y):return 8*min(x,y)+(x^y).bit_length()-1
def ep(e):return e//8,(e//8)^(1<<(e%8))

def geometry():
    faces={}
    for x,y in combinations(range(256),2):
        d=x^y
        if d.bit_count()!=2:continue
        i=d&-d;j=i^d
        f=tuple(sorted((edge(x,x^i),edge(x,x^j),edge(y,y^i),edge(y,y^j))))
        faces[f]=(min(x,y,x^i,x^j),d)
    assert len(faces)==1792
    stars=defaultdict(set)
    for f in faces:
        for e in f:stars[e].add(f)
    assert len(stars)==1024 and all(len(v)==7 for v in stars.values())
    return faces,stars

def census(faces,stars):
    def sig(row):return key(list(map(ep,row)))[0]
    known={}
    for k,name in [('g9-16.txt.gz','old-short.gz'),('distant/g9-16.txt.gz','old-distant.gz')]:
        words=gzip.decompress((DATA/name).read_bytes()).splitlines()
        for w in words:
            rep=sig(list(map(int,w.split())))
            known[rep]=k
    hist=defaultdict(lambda:[0]*9); fresh=[]; found=set();selected=[]
    for idx,row in enumerate(ALL):
        assert len(set(row))==len(row)==15
        parity=set()
        for e in row:parity.symmetric_difference_update(stars[e])
        assert len(parity)==53
        addresses=[faces[f] for f in parity];sd=[]
        for i in range(8):
            cross=sum(bool(d&(1<<i)) for v,d in addresses)
            hi=sum(bool(v&(1<<i)) for v,d in addresses if not d&(1<<i))
            sd.append((cross,min(hi,53-cross-hi)))
        assert min(s[0] for s in sd)==9 and (9,16) in sd
        rep=sig(row);assert rep not in found;found.add(rep)
        early=any(a==9 and b in (14,20,22) for a,b in sd)
        category='earlier-split' if early else known.get(rep,'new-to-comparison')
        odd=sum(sum(e%8==i for e in row)%2 for i in range(8))
        # Reconstruct the odd pair supports directly from the 53 physical squares.
        odd_pairs=set()
        for v,d in addresses:odd_pairs.symmetric_difference_update({d})
        assert len(odd_pairs)==odd*(8-odd)
        hist[category][odd]+=1
        if category=='new-to-comparison':
            fresh.append(idx)
            if len(odd_pairs)==7:selected.append(idx)
    assert len(found)==5439 and dict(hist)==review['weight_by_status'] and fresh==NEW and selected==IDS
    return {k:[sum(v),v[1]+v[7]] for k,v in hist.items()}

def clauses(c,row,faces,stars,meta):
    T=set(row); touched=set.union(*(stars[e] for e in T))
    D={f for f in touched if sum(e in T for e in f)%2}
    centers={x for e in T for x in ep(e)}|{x for f in D for e in f for x in ep(e)}
    represented={e for f in touched for e in f}|{edge(x,x^(1<<i)) for x in centers for i in range(8)}
    added={f for f in faces if f not in touched and all(e in represented for e in f)}
    full=sum(sum(e in T for e in f)>=2 for f in touched)
    geom=meta['base_geometry']
    assert (len(D),len(centers),len(represented),full,full-1)==(geom['eligible_empty'],
        geom['charge_vertices'],geom['physical_edges'],geom['eligible_full'],geom['budget'])
    assert len(added)==meta['added_odd_faces']
    want=set()
    for f in added|touched:
        for pattern in range(16):
            if pattern.bit_count()%2==(f in D) or (pattern==15 and f in D):
                want.add(tuple(sorted(-(e+1) if pattern>>i&1 else (e+1) for i,e in enumerate(f))))
    actual={tuple(sorted(row)) for row in c.cl if len(row)==4 and all(abs(l)<=2048 for l in row)}
    assert actual==want

def main():
    start=time.monotonic();man=json.loads((HERE/'manifest.json').read_bytes());records=man['cases']
    assert man['words_sha256']==WORD_SHA and man['counts_sha256']==BOOK_SHA
    for name,h in man['source_hashes'].items():assert sha((HERE/name).read_bytes())==h
    assert man['scope']==IDS==[r['row'] for r in records]+man['unprocessed']
    pilot=(HERE/'pilot.json').read_bytes()
    assert sha(pilot)==man['pilot_sha256'] and json.loads(pilot)['cases']==records[:4]
    faces,stars=geometry();breakdown=census(faces,stars)
    named={HERE/f'proofs/{r["row"]}.drat.gz' for r in records if r['status']=='UNSAT'}
    assert named==set((HERE/'proofs').glob('*.drat.gz'))
    with tempfile.TemporaryDirectory(prefix='adjacent59-cold-') as directory:
        t=Path(directory);exe=t/'checker';f=t/'in.cnf';p=t/'trace'
        subprocess.run(['gcc','-O2','-std=gnu99',str(DATA/'drat-trim.c'),'-o',str(exe)],check=True,capture_output=True)
        for n,r in enumerate(records):
            i=r['row'];c,m,raw=formula(i);assert all(r[k]==v for k,v in m.items())
            clauses(c,ALL[i],faces,stars,m)
            if r['status']=='UNSAT':
                trace=gzip.decompress((HERE/f'proofs/{i}.drat.gz').read_bytes())
                assert sha(trace)==r['proof_sha256'] and len(trace)==r['proof_bytes']
                f.write_bytes(raw);p.write_bytes(trace)
                result=subprocess.check_output([str(exe),str(f),str(p)],stderr=subprocess.STDOUT)
                assert b's VERIFIED' in result
            elif r['status']=='SAT':
                g=r['local_positive_edges'];assert len(set(g))==len(g) and set(g)<=set(stars)
                v=c.extend_raw(g)
                assert all(any(v[abs(l)]==(l>0) for l in row) for row in c.cl)
            else:assert r['status']=='UNKNOWN'
            if (n+1)%50==0:print('checked',n+1,flush=True)
    child=resource.getrusage(resource.RUSAGE_CHILDREN)
    result=dict(parent_census=breakdown,new_count=len(NEW),selected=len(IDS),checked=len(records),
        status_counts=dict(Counter(r['status'] for r in records)),not_processed=man['unprocessed'],
        local_sat=[r['row'] for r in records if r['status']=='SAT'],unknown=[r['row'] for r in records if r['status']=='UNKNOWN'],
        proof_bytes=sum(r.get('proof_bytes',0) for r in records),cpu_seconds=round(time.process_time()+child.ru_utime+child.ru_stime,4),
        wall_seconds=round(time.monotonic()-start,4),max_rss_kib=max(resource.getrusage(resource.RUSAGE_SELF).ru_maxrss,child.ru_maxrss))
    return result

if __name__=='__main__':print(json.dumps(main()))
