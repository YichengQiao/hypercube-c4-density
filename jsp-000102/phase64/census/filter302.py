import argparse,json,gzip,resource,time,subprocess,tempfile
from conditions import D, charts, forms
from pathlib import Path
def main():
    p=argparse.ArgumentParser();p.add_argument('--record',action='store_true');opt=p.parse_args()
    gs=json.loads((D/'facet302.json').read_bytes())['classes'];ps=json.loads((D/'period302.json').read_bytes())['fixed_half_periods']
    data={k:xs for k,*xs in json.loads(gzip.decompress((D/'conditional-prices.json.gz').read_bytes()))}
    holes=gzip.decompress((D/'period302-open.txt.gz').read_bytes());source=[str(len(holes.splitlines())),holes.decode()]
    for i,g in enumerate(gs):
        if not ps[i]:continue
        source.append(str(i))
        for required,cs in charts(g[:7]):
            source.append(str(required))
            for mask,key,j in cs:
                source.append(f'{mask:x} '+' '.join(str(data[key][h]) for h in forms()[j][1]))
    st=time.monotonic()
    with tempfile.TemporaryDirectory() as tmp:
        exe=Path(tmp)/'joint';subprocess.run(['g++','-std=c++20','-O3','-march=native',D/'filter302.cpp','-o',exe],check=True)
        result=subprocess.run([exe],input='\n'.join(source).encode(),stdout=subprocess.PIPE,stderr=subprocess.PIPE,check=True)
    print(result.stderr.decode(),flush=True);ch=resource.getrusage(resource.RUSAGE_CHILDREN)
    for name,raw in [('filter302.txt',result.stderr),('filter302-open.txt.gz',result.stdout)]:
        f=D/name
        if opt.record:f.write_bytes(gzip.compress(raw,mtime=0) if f.suffix=='.gz' else raw)
        else:assert (gzip.decompress(f.read_bytes()) if f.suffix=='.gz' else f.read_bytes())==raw
    print('cpu',round(time.process_time()+ch.ru_utime+ch.ru_stime,3),'wall',round(time.monotonic()-st,3),'rss',ch.ru_maxrss,flush=True)
if __name__=='__main__':main()
