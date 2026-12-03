import argparse,collections,gzip,json,hashlib,subprocess,tempfile,time
from pathlib import Path
from physical import P,cpu,graph,inspect

def main():
    ap=argparse.ArgumentParser();ap.add_argument('--record',action='store_true');op=ap.parse_args()
    t=time.monotonic();start=cpu();charts=json.loads(gzip.decompress((P/'classes.json.gz').read_bytes()))
    with tempfile.TemporaryDirectory() as tmp:
        exe=Path(tmp)/'g';subprocess.run(['g++','-O3','-std=c++20',P/'gauges.cpp','-o',exe],check=True)
        inp=''.join(f'{i} {int(h,16)} '+' '.join(map(str,d))+'\n' for i,(h,d,_) in enumerate(charts))
        out=subprocess.check_output([exe],input=inp,text=True)
    rows=collections.defaultdict(list)
    for ln in out.splitlines():
        i,*ws=map(int,ln.split());w=sum(s<<(64*j) for j,s in enumerate(ws))
        rows[i].append(hex(w))
    assert all(len(v)==len(set(v)) for v in rows.values())
    for i,ws in rows.items():
        H,d,_=charts[i]
        for w in ws:
            ds,hist=inspect(graph(int(H,16),int(w,16)));assert ds==[*d,52] and hist==[0,108,0,564,0]
    sortedrows=[[i,sorted(v)] for i,v in sorted(rows.items())]
    f=P/'odd-words.json.gz';use=dict(cpu=round(cpu()-start,3),wall=round(time.monotonic()-t,3))
    if op.record:f.write_bytes(gzip.compress(json.dumps(dict(checked=sortedrows,usage=use),separators=(',',':')).encode(),mtime=0))
    else:assert json.loads(gzip.decompress(f.read_bytes()))['checked']==sortedrows
    print([(i,len(v)) for i,v in sorted(rows.items())],sum(map(len,rows.values())),use)
if __name__=='__main__':main()

