from pilot import *
from collections import Counter
import hashlib
def reduce(t,files):
    seen=set();words=[]
    if not(t/'key').is_file():
        sp.run(['g++','-O3','-mpopcnt','-std=c++20',M/'key.cpp','-o',t/'key'],check=True)
    for f in files:
        v,a,b,k=map(int,f.stem.split('_'))
        data=json.loads(gzip.decompress(f.read_bytes()))
        part=[tuple(r[1:])for r in data if r[0]=='word']
        before=len(words)
        for w in part:
            if w in seen:continue
            words.append((f.stem,w));seen.add(w)
        print(a,k,'raw',len(part),'new words',len(words)-before,flush=True)
    b=''.join('11 '+str(len(w))+' '+' '.join(map(str,w))+'\n'for _,w in words).encode()
    q=list(map(int,sp.check_output(t/'key',input=b).split()))
    assert len(q)==len(words)
    return [r for i,r in enumerate(words)if i==q[i]]
if __name__=='__main__':
    t=Path('/tmp/el83')
    files=sorted(t.glob('11_*.gz'))
    x=reduce(t,files)
    print(len(x),Counter(tag for tag,w in x))
    (t/'all.gz').write_bytes(gzip.compress(json.dumps(x).encode(),mtime=0))
