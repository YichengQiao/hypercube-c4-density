from spec import *
import struct,hashlib,math
def run(b,d):
    fr=collections.Counter()
    with (d/'130b').open('wb')as f:
        for k in range(18,22):
            a=gzip.decompress((b/f'u{k}.gz').read_bytes())
            if k<21:key=json.loads((D.parent/f'sixwide/{k}.json').read_bytes())['checked']['output_hash']
            else:key=json.loads((D.parent/'six21/merge.json').read_bytes())['checked']['packed_sha']
            assert key==hashlib.sha256(a).hexdigest()
            for x in struct.iter_unpack('<8I',a):
                q=tuple(sorted(v.bit_count()for v in x[:6]))
                fr[q]+=x[6]
            f.write(a)
    assert sum(fr.values())==60176851200
    for i in range(3):
        req=list(map(int,(d/str(i)).open().readline().split()))
        out=[]
        for s in spectra(132):
            for t in set(itertools.permutations(s)):
                u=tuple(sorted(x-y for x,y in zip(req,t)))
                if u in fr:out.append((fr[u]//len(set(itertools.permutations(u))),t,u))
        print(i,len(out),sum(n for n,t,u in out),max(n for n,t,u in out))
        (d/f's{i}').write_text(''.join(' '.join(map(str,[n,*t,*u]))+'\n'for n,t,u in sorted(out)))
if __name__=='__main__':run(*map(Path,sys.argv[1:]))
