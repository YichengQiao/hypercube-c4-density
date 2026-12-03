"""Cross-check rotated words, tile counts and grid coupling using uncompressed vectors."""
from cross import *
def verify_words():
 W=words()
 for g,z in zip(W[::2],W[1::2]):
    h=0
    for i in range(7):
        k=3-i if i in (1,2)else i
        for p in range(128):
           if p>>i&1:continue
           r=(p&121)|((p&2)<<1)|((p&4)>>1)
           u=(p%(1<<i))+((p>>(i+1))<<i)
           v=(r%(1<<k))+((r>>(k+1))<<k)
           h|=(g>>(64*i+u)&1)<<(64*k+v)
    assert h==z
def main(d):
 t=cpu();verify_words()
 s=(HERE/'tiles.cpp').read_text().replace('a[n+4]=popcount(U(g[j]&mask[i-(j<i)]));','''a[n+4]=0;
   for(int v=0;v<32;v++)if(!(v&(1<<j|1<<i)))a[n+4]+=g[j]>>slot(v,j)&1;''')
 def built(d,token):
    if (HERE/'cross.cpp').read_bytes()==token:token=(HERE/'audit.cpp').read_bytes()
    else:
       tail=(HERE/'tiles.cpp').read_text().encode()
       assert token.endswith(tail)
       token=token[:-len(tail)]+s.encode()
    orig(d,token)
 orig=old.compile
 old.compile=built
 blob=coupled(d,1,json.load(gzip.open(HERE/'prices.json.gz')),gzip.open(HERE/'survived.gz').readlines())
 assert blob==gzip.decompress((HERE/'coupled.gz').read_bytes())
 report=dict(output=digest(blob),cpu=cpu()-t)
 print(report)
 path=HERE/'audit.json'
 if '--record'in sys.argv:path.write_text(json.dumps(report)+'\n')
 else:assert report['output']==json.loads(path.read_text())['output']
if __name__=='__main__':
 if not __debug__:raise ValueError()
 with tempfile.TemporaryDirectory()as d:main(Path(d))
