from mid import *
import hashlib
def digest(b):
    return hashlib.sha256(b).hexdigest()
def combine(t,vs):
    rows=[r for r in groups(17) if r[0] in vs]
    summary=[]
    W=[[0,w] for w in json.loads((P/'words.json').read_text())]
    labels=sorted({tuple(r[:4]) for r in rows})
    for key in labels:
        raw=gzip.decompress((t/('_'.join(map(str,key))+'.gz')).read_bytes())
        trace=json.loads(raw)
        summary.append([list(key),digest(raw),[r for r in trace if r[0]!='word']])
        W.extend([key[0],r[1:]]for r in trace if r[0]=='word')
    W.sort(key=lambda x:(x[0],len(x[1]),x[1]))
    subprocess.run(['g++','-O3','-mpopcnt','-std=c++20',Path(__file__).with_name('key.cpp'),'-o',t/'key'],check=True)
    src=''.join(' '.join(map(str,[v,len(w),*w]))+'\n' for v,w in W).encode()
    idx=list(map(int,subprocess.check_output([t/'key'],input=src).split()))
    assert len(W)==len(idx)
    words=[row for i,row in enumerate(W) if i==idx[i] and row[0]]
    for x in (W,words):
        print(Counter((v,len(w)) for v,w in x))
    print('19-word images',Counter((v,W[j][0],len(W[j][1])) for (v,w),j in zip(W,idx) if v and len(w)>17))
    return dict(rows=rows,summary=summary,idx=idx,words=words)
if __name__=='__main__':
    vs=[5,7,9,11,13]
    if '3' in sys.argv:vs=[3]
    data=combine(Path('/tmp/mid82'),vs)
    Path('three.gz' if vs==[3] else 'mid.gz').write_bytes(gzip.compress(json.dumps(data).encode(),mtime=0))
