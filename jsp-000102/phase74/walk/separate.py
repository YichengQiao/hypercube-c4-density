"""Arbitrary star edits at distance-three separated sites in each seven-face."""
from run import *
def main(pilot,rec):
    t=cpu()
    seeds=[J/'phase56/layers-a/pool-299-0.edges',J/'phase62/layers/source-legal.edges',D/'nonodd.edges']
    assert [stats(p)for p in seeds]==json.loads((D/'result.json').read_bytes())['checked']['sources']
    data=('3\n'+''.join(p.read_text().strip()+'\n' for p in seeds)).encode()
    s=''.join((D/p).read_text().split('int main(')[0]for p in ['walk.cpp','stars.cpp'])+(D/'separate.cpp').read_text()
    with tempfile.TemporaryDirectory()as td:
        exe=Path(td)/'run';sol=Path(td)/'winner.edges'
        subprocess.run(['g++','-std=c++20','-O3','-march=native','-x','c++','-','-o',exe],input=s.encode(),check=True)
        raw=subprocess.check_output([exe,str(int(pilot)),sol],input=data,timeout=43)
        if sol.exists():
            shutil.copyfile(sol,D/'winner.edges')
            print(stats(sol));return
    rows=[list(map(int,l.split()))for l in raw.splitlines()]
    assert [a[:3]for a in rows]==[[c,i,j]for c in range(1 if pilot else 8)for i in range(6)for j in range(i,6)]
    assert all(a[6]==645120 for a in rows)
    ck=dict(rows=rows,totals=list(map(sum,zip(*rows)))[6:])
    out=dict(checked=ck,cpu_s=cpu()-t,peak_kib=resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss)
    dest=D/('prefix.json'if pilot else 'separate.json')
    if rec:dest.write_text(json.dumps(out,indent=1)+'\n')
    if dest.exists():assert json.loads(dest.read_text())['checked']==ck
    print(ck['totals'],out['cpu_s'],out['peak_kib'])
if __name__=='__main__':main('--pilot'in sys.argv,'--record'in sys.argv)
