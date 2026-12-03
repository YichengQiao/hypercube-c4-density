from scalar import *
import subprocess,tempfile,resource,hashlib
from quotient import partition,columns
from bd import match
def cpu():
    u=resource.getrusage(resource.RUSAGE_CHILDREN)
    return time.process_time()+u.ru_utime+u.ru_stime
def packed(x):return json.dumps(x,separators=(',',':')).encode()
def sha(s):return hashlib.sha256(s).hexdigest()
def replay():
    start=cpu();inputs=[J/f'phase64/census/atlas{n}.json.gz' for n in (131,132)]
    with tempfile.TemporaryDirectory()as tmp:
        w=Path(tmp)
        for f in ['sc','physical']:subprocess.run(['g++','-O3','-march=native','-std=c++20',D/(f+'.cpp'),'-o',w/f],check=True)
        def run(args,data):
            x=subprocess.run([w/args[0],*args[1:]],input=data,check=True,capture_output=True)
            return [[int(v)for v in a.split()]for a in x.stdout.splitlines()]
        atlas=''.join(' '.join(map(str,[n,*r[:6]]))+'\n'for n,a in zip((131,132),inputs) for r in json.loads(gzip.decompress(a.read_bytes()))['graphs']).encode()
        signatures=''.join(' '.join(map(str,(n,*sum(q,()))))+'\n'for n,t in census().items()for q in sorted(t)).encode()
        scalar=run(['sc'],signatures)
        charts=run(['physical'],atlas)
        kept=match(scalar,charts)
        assert len(scalar)==566 and len(kept)==94
        assert all(sum(r[12:17])>=107 and sum(r[17:22])>=107 for r in kept)
        triples=run(['physical','join'],atlas)
    for r in triples:
        assert [sum(q.bit_count()for q in r[i:i+10])for i in (2,12,22)]==[111,108,108]
        assert sorted(columns(r))==[18,20,20,20,20] and all(h.bit_count()==8 for h in r[:2])
    reps,maps=partition(triples)
    assert len(triples)==60 and len(reps)==23
    ck=dict(inputs={p.name:sha(p.read_bytes()) for p in inputs},
        counts=[len(t) for t in (scalar,charts,kept,triples,reps)],
        sha=[sha(packed(a)) for a in (scalar,charts,kept)],triples=triples,reps=reps,maps=maps)
    f=D/'boards.json'
    dt=round(cpu()-start,3)
    if '--record' in sys.argv:f.write_bytes(packed(dict(checked=ck,cpu_s=dt))+b'\n')
    else:assert json.loads(f.read_bytes())['checked']==ck
    print(ck['counts'],dt)
if __name__=='__main__':replay()
