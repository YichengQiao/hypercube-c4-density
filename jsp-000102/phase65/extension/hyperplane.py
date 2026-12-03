"""Exhaust both affine cosets under permutations and check 120 conditional counts."""
from halves import *
from math import comb
def replay(record):
    started=cost()
    with tempfile.TemporaryDirectory() as tmp:
        wd=Path(tmp);exe=wd/'front';tail=wd/'roots12to19'
        sp.run(['g++','-std=c++20','-O3','-march=native',D/'hyperplane.cpp','-o',exe],check=True)
        result=sp.run([exe,'-1',tail,'12'],input=inp(),capture_output=True,check=True)
        final=tail.read_bytes()
    rows=result.stdout.splitlines()
    name,spl,other,total,cut,unc=rows[0].split();assert name==b'front' and int(total)==comb(32,14)
    report=[];allowed={(r,k,b):0 for r in range(20) for k in range(3) for b in range(2)}
    for row in rows[1:]:
        name,r,k,b,n,example,*hist=row.split();r,k,b,n=map(int,(r,k,b,n));hist=list(map(int,hist))
        assert (r,k,b) in allowed and n==sum(hist);allowed[r,k,b]=n
        report.append([r,k,b,n,example.decode(),hist])
    assert len(report)==120 and len({tuple(q[:3]) for q in report})==120
    raw_by_root={i:[] for i in range(12,20)}
    byroot={}
    for line in final.splitlines(keepends=True):
        r,word,slack=line.split();raw_by_root[int(r)].append(line)
    parity=[sum(1<<x for x in range(64) if ((x&(63^(1<<k))).bit_count()&1)==1) for k in range(3)]
    for r,lines in raw_by_root.items():
        lookup={}
        groups=collections.Counter()
        for line in lines:
            i,word,slack=line.split();m=int(word,16);assert m not in lookup and m.bit_count()==14
            # Each of the three carriers is read from an independently constructed parity mask.
            family=[(k,b) for k,face in enumerate(parity) for b in range(2) if (not (m & (~face if b else face)))]
            assert len(family)==1
            lookup[m]=int(slack);groups[family[0]]+=1
        for kb,v in groups.items():assert allowed[r,*kb]==v
        saved=b''.join(lines);name=D/f'root{r}-allowed.txt.gz'
        if record:name.write_bytes(gzip.compress(saved,mtime=0))
        else:assert gzip.decompress(name.read_bytes())==saved
        byroot[r]=[len(lookup),sha256(saved).hexdigest()]
    checked=dict(far_count=int(total),separable=int(spl),coupled=int(other),after_separable=int(cut),
        after_coupled=int(unc),root_coset_rows=report,total_root_masks=sum(allowed.values()),selected=byroot)
    checked=json.loads(json.dumps(checked))
    c=dict(cpu_s=round(cost()-started,4),peak_KiB=max(resource.getrusage(j).ru_maxrss for j in (resource.RUSAGE_SELF,resource.RUSAGE_CHILDREN)))
    fn=D/'hyperplane.json'
    if record:fn.write_text(json.dumps(dict(checked=checked,cost=c),separators=(',',':'))+'\n')
    else:assert checked==json.loads(fn.read_bytes())['checked']
    print('far',total.decode(),cut.decode(),unc.decode(),'root/masks',sum(allowed.values()),'selected',sum(z[0] for z in byroot.values()),c)
if __name__=='__main__':replay('--record' in sys.argv)
