from run import *
def main(pilot,rec):
    t=cpu()
    seeds=[J/'phase56/layers-a/pool-299-0.edges',J/'phase62/layers/source-legal.edges',D/'nonodd.edges']
    assert [stats(p)for p in seeds]==json.loads((D/'result.json').read_bytes())['checked']['sources']
    data=('3\n'+''.join(p.read_text().strip()+'\n' for p in seeds)).encode()
    s=(D/'walk.cpp').read_text().split('int main(')[0]+(D/'stars.cpp').read_text()
    with tempfile.TemporaryDirectory()as td:
        exe=Path(td)/'run';sol=Path(td)/'winner.edges'
        subprocess.run(['g++','-std=c++20','-O3','-march=native','-x','c++','-','-o',exe],input=s.encode(),check=True)
        raw=subprocess.check_output([exe,str(int(not pilot)),sol],input=data,timeout=38)
        if sol.exists():
            shutil.copyfile(sol,D/'winner.edges')
            print(stats(sol));return
    rows=[list(map(int,l.split()))for l in raw.splitlines()]
    assert [a[:2]for a in rows]==[[s,c]for s in range(3)for c in range(8)]
    assert all(a[4]==645120 for a in rows)
    ck=dict(rows=rows,totals=list(map(sum,zip(*rows)))[4:])
    out=dict(checked=ck,cpu_s=cpu()-t,peak_kib=resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss)
    dest=D/('estimate.json'if pilot else 'stars.json')
    if rec:dest.write_text(json.dumps(out,indent=1)+'\n')
    if dest.exists():assert json.loads(dest.read_text())['checked']==ck
    print(out)
if __name__=='__main__':main('--pilot'in sys.argv,'--record'in sys.argv)
