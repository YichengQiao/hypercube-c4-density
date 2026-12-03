"""Full near 248/minimum-38 prism join census with no opposite quotas."""
from pathlib import Path
import sys
N=Path(__file__).resolve().parent;B=N.parents[1]/'phase74/both'
sys.path.insert(0,str(B))
from roots import *
def code75():
    src=code().split("int main(")[0]
    src+=(B/'children.cpp').read_text().split("int perm(")[0]
    src+=(B.parent/'equality/joins.cpp').read_text().split("int main(")[0].replace(' 37',' 38')
    return src+(N/'scan.cpp').read_text()
def banks75():
    raw=gzip.decompress((L/'atlas.gz').read_bytes())
    assert sha(raw)==read(L/'atlas.json')['checked']['packed_sha']
    lo=[list(r[:7])for r in struct.iter_unpack('<8I',raw)]
    up=[j+[v]for j,v in zip(read(J/'phase73/min37/prisms.json.gz')['low'],read(B.parent/'equality/volume.json.gz'),strict=True)]
    def get(n):return [w[:7]for w in read(J/f'phase64/census/atlas{n}.json.gz')['graphs']if 25 in [u.bit_count()for u in w[:6]]]
    return [get(131),up,lo,get(132)]
def run(full,rec):
    t=cpu();data=lines(banks75())
    with tempfile.TemporaryDirectory()as td:
        p=Path(td)/'run';compile(code75(),p)
        r=subprocess.run([p,str(int(full))],input=data,capture_output=True,timeout=145,check=True)
    stats=[list(map(int,z.split()[:-1]))for z in r.stderr.splitlines()]
    if full:assert [s[1]for s in stats]==[1484405760,2019194880]and [s[4]for s in stats]==[222,391]
    ck=dict(data=sha(data),rows=stats,sha=sha(r.stdout))
    v=dict(checked=ck,cpu_s=cpu()-t,peak_kib=resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss)
    f=N/('generation.json'if full else 'pilot.json')
    if rec:
        f.write_text(json.dumps(v,indent=1)+'\n')
        if full:(N/'raw.txt.gz').write_bytes(gzip.compress(r.stdout,mtime=0))
    if f.exists():assert read(f)['checked']==ck
    if full:assert gzip.decompress((N/'raw.txt.gz').read_bytes())==r.stdout
    print(v)
if __name__=='__main__':run('--pilot'not in sys.argv,'--record'in sys.argv)
