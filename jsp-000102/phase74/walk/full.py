"""All 48 facets, with independent star edits and arbitrary alignments."""
from run import *
def main(pilot,rec):
    t=cpu()
    seeds=[J/'phase56/layers-a/pool-299-0.edges',J/'phase62/layers/source-legal.edges',D/'nonodd.edges']
    assert [stats(p)for p in seeds]==json.loads((D/'result.json').read_bytes())['checked']['sources']
    data=('3\n'+''.join(p.read_text().strip()+'\n' for p in seeds)).encode()
    s=''.join((D/p).read_text().split('int main(')[0]for p in ['walk.cpp','stars.cpp','separate.cpp'])+(D/'full.cpp').read_text()
    with tempfile.TemporaryDirectory()as td:
        exe=Path(td)/'run';sol=Path(td)/'winner.edges'
        subprocess.run(['g++','-std=c++20','-O3','-march=native','-x','c++','-','-o',exe],input=s.encode(),check=True)
        raw=subprocess.check_output([exe,str(int(pilot)),sol],input=data,timeout=55)
        if sol.exists():
            shutil.copyfile(sol,D/'winner.edges')
            print(stats(sol));return
    rows=[list(map(int,l.split()))for l in raw.splitlines()]
    n=8 if pilot else 48
    assert rows[-1][0]==n*(n+1)//2*645120
    survivors={(i,j):(a,b)for i,j,a,b in rows[:-1]}
    for c,i,j,_,_,_,_,a,b in json.loads((D/'separate.json').read_bytes())['checked']['rows']:
        x,y=6*c+i,6*c+j
        if y<n:assert survivors.get((x,y),(0,0))==(a,b)
    ck=dict(rows=rows[:-1],totals=rows[-1]+list(map(sum,zip(*rows[:-1])))[2:])
    out=dict(checked=ck,cpu_s=cpu()-t,peak_kib=resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss)
    dest=D/('sample.json'if pilot else 'full.json')
    if rec:dest.write_text(json.dumps(out,indent=1)+'\n')
    if dest.exists():assert json.loads(dest.read_text())['checked']==ck
    print(ck['totals'],out['cpu_s'],out['peak_kib'])
if __name__=='__main__':main('--pilot'in sys.argv,'--record'in sys.argv)
