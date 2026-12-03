from setup import *
import struct
def bank(t):
    with (t/'six').open('wb') as f:
        for k in range(18,22):
            b=gzip.decompress((J/f'phase73/atlas/u{k}.gz').read_bytes())
            f.write(b''.join(b[j:j+24] for j in range(0,len(b),32)))
        for i in (131,132):
            z=json.load(gzip.open(J/f'phase64/census/atlas{i}.json.gz'))['graphs']
            f.write(b''.join(struct.pack('<6I',*row[:6])for row in z))
def probe(t):
    st=cpu();bank(t)
    sp.run(['g++','-std=c++20','-O3','-march=native',HERE/'joint.cpp','-o',t/'probe'],check=True)
    for n in (3,1):
        A=base(t,n)[3]
        raw=''.join(' '.join(map(str,x[0]+x[1]+x[2]+x[3]+x[6]))+'\n'for x in A)
        (t/f'room{n}').write_text(raw)
        out=sp.run([t/'probe',t/'six',t/f'pairs{n}'],input=raw.encode(),capture_output=True)
        print(out.stderr.decode(),flush=True)
        out.check_returncode()
        print(hashlib.sha256((t/f'pairs{n}').read_bytes()).hexdigest(),cpu()-st)
if __name__=='__main__':probe(Path('/tmp/x87'))
