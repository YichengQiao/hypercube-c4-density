"""Physical truth tables and an alternate complete placement scan."""
from test import *
def main(rec):
    t=cpu()
    raw=data().decode().splitlines();assert raw[0]=='3'
    graphs=[[list(map(int,s.split()))for s in raw[1+682*k:683+682*k]]for k in range(3)]
    grids=[]
    for i in range(8):
        strip=lambda x:x%2**i+((x>>i>>1)<<i)
        for g in graphs:
            for h in range(2):
                w=[0]*7
                for x,y in g:
                    if (x>>i&1)==(y>>i&1)==h:
                        a,b=strip(x),strip(y)
                        z=b if a.bit_count()%2 else a
                        w[(a^b).bit_length()-1]|=1<<(z//2)
                grids.append(w)
    bank=('48\n'+'\n'.join(' '.join(map(str,w))for w in grids)+'\n').encode()
    pre=''.join((D/p).read_text().split('int main(')[0]for p in ['walk.cpp','stars.cpp','separate.cpp'])
    pre+=(D/'independent.cpp').read_text().split('int main(')[0].replace('void check(','int check(').replace('assert(n>=goal);','return n;')
    src=pre+''.join((H/p).read_text()for p in ['local.cpp','physical.cpp','independent.cpp'])
    with tempfile.TemporaryDirectory()as td:
        exe=Path(td)/'run'
        subprocess.run(['g++','-std=c++20','-O3','-march=native','-x','c++','-','-o',exe],input=src.encode(),check=True)
        r=subprocess.run([exe],input=bank,capture_output=True,timeout=75)
        if r.returncode:print(r.stderr[-2000:]);r.check_returncode()
    ck=dict(bank=[list(map(int,l.split()))for l in r.stderr.splitlines()],counts=list(map(int,r.stdout.split())))
    ref=json.loads((H/'result.json').read_bytes())['checked']
    assert ck['bank']==ref['bank']
    assert all(ck['counts'][k]==ref['counts'][k]for k in [0,2])
    out=dict(checked=ck,cpu_s=cpu()-t,peak_kib=resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss)
    f=H/'independent.json'
    if rec:f.write_text(json.dumps(out,indent=1)+'\n')
    assert json.loads(f.read_text())['checked']==ck
    print(ck['counts'],out['cpu_s'],out['peak_kib'])
if __name__=='__main__':main('--record'in sys.argv)
