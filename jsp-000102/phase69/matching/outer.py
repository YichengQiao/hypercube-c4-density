"""Pointed near examples tested against every compatible orientation of both far sheets."""
from shores import *
from k4 import physical,matchcert
def adjacency(g):
    adj=[0]*64
    for x,y in physical(g):adj[x]|=x^y;adj[y]|=x^y
    return adj
def textrows(rows):return ''.join(' '.join(map(str,r))+'\n' for r in rows)
def run():
    import argparse
    p=argparse.ArgumentParser();p.add_argument('count',type=int);p.add_argument('--record',action='store_true');arg=p.parse_args()
    start=cpu();nears=data();ids=[i*len(nears)//arg.count for i in range(arg.count)]
    atlas=json.loads(gzip.decompress((J/'phase64/census/atlas132.json.gz').read_bytes()))['graphs']
    tdsource=J/'phase68/construction/far.cpp'
    with tempfile.TemporaryDirectory() as td:
        tmp=Path(td);exe=tmp/'search'
        subprocess.run(['g++','-O3','-std=c++20','-march=native',tdsource,'-o',exe],check=True)
        (tmp/'atlas').write_text(textrows([[i,*adjacency(b[:6])] for i,b in enumerate(atlas)]))
        (tmp/'rows').write_text(textrows([[i,0,*adjacency(nears[i][0]),*adjacency(nears[i][1])] for i in ids]))
        rr=subprocess.run([exe,tmp/'atlas',tmp/'rows',tmp/'out'],capture_output=True,check=True)
        txt=(tmp/'out').read_text().splitlines()
    results=[list(map(int,v.split()[1:])) for v in txt if v.startswith('N ')]
    ck=dict(rows=results,counts=rr.stderr.decode().strip(),sample_ids=ids,decided=sum(v[2]>=44 for v in results))
    us=dict(cpu_seconds=round(cpu()-start,3),peak_kib=resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss)
    f=D/f'outer-{arg.count}.json'
    if arg.record:f.write_text(json.dumps(dict(checked=ck,usage=us),indent=1)+'\n')
    else:assert json.loads(f.read_bytes())['checked']==ck
    print(ck['counts'],Counter(v[2] for v in results),us)
if __name__=='__main__':run()

