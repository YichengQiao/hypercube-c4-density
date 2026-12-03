from local import *
import struct
J=D.parents[1]
def build_profiles(d):
 a=[]
 for k in range(18,22):
    b=gzip.decompress((J/f'phase73/atlas/u{k}.gz').read_bytes())
    a.append(b''.join(b[j:j+24] for j in range(0,len(b),32)))
 for i in (131,132):
    z=json.load(gzip.open(J/f'phase64/census/atlas{i}.json.gz'))['graphs']
    a.append(b''.join(struct.pack('<6I',*row[:6])for row in z))
 sp.run(['g++','-std=c++20','-march=native','-O3',D/'profile.cpp','-o',d/'profile'],check=True)
 v=sp.run([d/'profile'],input=b''.join(a),stdout=sp.PIPE,check=True).stdout
 (d/'prof').write_bytes(v);print(len(v.splitlines()),hashlib.sha256(v).hexdigest())
if __name__=='__main__':build_profiles(Path(sys.argv[1]))
