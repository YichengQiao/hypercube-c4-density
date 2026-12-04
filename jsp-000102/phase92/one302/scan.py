"""Test every single-edge extension of the surviving far facets."""
import sys,subprocess,tempfile,json,hashlib,collections,gzip,resource
from pathlib import Path
P=Path(__file__).resolve().parent
B=P.parents[1]/'phase91/base2'
sys.path.insert(0,str(B))
import transfer
def selected(k):
    old=json.loads((B/'totals.json').read_text())[str(k)]
    dead=set(old['additional_ids'])
    rows=[(i,d,f)for i,(_,_,d,f)in enumerate(transfer.rows(k))if i not in dead]
    assert [sum(d==t for i,d,f in rows)for t in(0,2,4)]==old['remaining']
    return rows
def test(k,ex):
    X=selected(k)
    raw=b''.join(f.to_bytes(56,'little')for i,d,f in X)
    matches=subprocess.check_output([ex],input=raw)
    groups=collections.defaultdict(list)
    for l in matches.splitlines():
        j,e=map(int,l.split())
        i,d,f=X[j]
        b=f|1<<e
        assert b.bit_count()==302
        groups[b].append((i,d,e))
    c=collections.Counter((d,e//64)for g in groups.values()for i,d,e in g)
    print(k,len(X),len(groups),collections.Counter(map(len,groups.values())),c,flush=True)
    data=json.dumps([[hex(b),g]for b,g in groups.items()],separators=(',',':')).encode()
    dest=P/f'grow{k}.gz'
    if '--record' in sys.argv:
        assert not dest.exists()
        dest.write_bytes(gzip.compress(data,mtime=0))
    else:assert gzip.decompress(dest.read_bytes())==data
    return dict(labels=len(X),unique_growing=len({i for g in groups.values()for i,d,e in g}),grown_words=len(groups),links=sum(c.values()),direct_sizes=sorted(collections.Counter(map(len,groups.values())).items()),by_distance_axis=[[d,j,n]for(d,j),n in sorted(c.items())],input_sha=hashlib.sha256(raw).hexdigest(),words_sha=hashlib.sha256(data).hexdigest())
if __name__=='__main__':
    with tempfile.TemporaryDirectory()as tmp:
        ex=Path(tmp)/'grow'
        subprocess.run(['g++','-std=c++20','-O3',P/'grow.cpp','-o',ex],check=True)
        out={k:test(k,ex) for k in(2,7)}
    data=json.dumps(out,indent=1)+'\n'
    f=P/'scan.json'
    if '--record'in sys.argv:
        assert not f.exists()
        f.write_text(data)
    else:assert f.read_text()==data
    u=[resource.getrusage(t)for t in(0,-1)]
    print(dict(cpu=sum(a.ru_utime+a.ru_stime for a in u), peak_kib=max(a.ru_maxrss for a in u)))
