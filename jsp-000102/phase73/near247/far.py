"""Try for an independent set of 37 far heavy sites in each remaining paired spectrum."""
from survey import *
def sigs():
    r=read(D/'six.json.gz')['checked']
    u=set((36,*sorted(s[2:]))for s,w in zip(r['maps'],r['rows'])if w[1])
    return [(x,y)for x,y in catalogue()if x in u]
def main(o):
    t=cpu();pairs=sigs();payload=[]
    def put(rs):
        payload.append(str(len(rs)))
        payload.extend(' '.join(map(str,x))for x in rs)
    for n in [132,131]:put([r[:6]for r in read(J/f'phase64/census/atlas{n}.json.gz')['graphs']])
    put([sum((list(a)for a in sig),[])for z,sig in pairs])
    with tempfile.TemporaryDirectory()as tmp:
        exe=Path(tmp)/'check'
        subprocess.run(['g++','-O3','-march=native','-std=c++20',D/'far.cpp','-o',exe],check=True)
        out=subprocess.check_output([exe],input=('\n'.join(payload)+'\n').encode(),timeout=20)
    rec=[[q,sig,*map(int,s.split())]for (q,sig),s in zip(pairs,out.splitlines(),strict=True)]
    print([(q[2],q[3])for q in rec],cpu()-t)
    path=D/'far.json'
    if o:path.write_text(json.dumps(dict(checked=rec,cpu_s=cpu()-t))+'\n')
    assert json.loads(json.dumps(rec))==json.loads(path.read_bytes())['checked']
if __name__=='__main__':main('--record'in sys.argv)

