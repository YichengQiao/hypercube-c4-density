import json,gzip,time,tempfile,subprocess,sys,resource
from pathlib import Path
from conditions import D
def main():
    st=time.monotonic();caps={w:row for w,*row in json.loads(gzip.decompress((D/'conditional-prices.json.gz').read_bytes()))}
    keys=[list(map(int,r.split()[:2])) for r in gzip.decompress((D/'optimal302-tables.txt.gz').read_bytes()).splitlines()]
    with tempfile.TemporaryDirectory() as tmp:
        exe=Path(tmp)/'slots';subprocess.run(['g++','-std=c++20','-O3','-march=native','-DQ8_SLOT_SIGNATURE',D/'optimal.cpp','-o',exe],check=True)
        stream=subprocess.check_output([exe],input=''.join(f'{w} {h} {caps[w][h]}\n' for w,h in keys).encode())
    f=D/'slot302.txt.gz'
    if '--record' in sys.argv:f.write_bytes(gzip.compress(stream,mtime=0))
    else:assert gzip.decompress(f.read_bytes())==stream
    sizes=[len(x.split())-2 for x in stream.splitlines()];ch=resource.getrusage(resource.RUSAGE_CHILDREN)
    print('tables',len(sizes),'max',max(sizes),'total',sum(sizes),'cpu',round(time.process_time()+ch.ru_utime+ch.ru_stime,3),'wall',round(time.monotonic()-st,3),flush=True)
if __name__=='__main__':main()
