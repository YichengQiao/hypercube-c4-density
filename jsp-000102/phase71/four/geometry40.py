"""Physical join with the unprescribed A and C heavy edges allowed."""
from scan71 import *
from bset import data
from posrows import build
from final import terms
from collections import Counter
def lines(xs):return ''.join(' '.join(map(str,r))+'\n' for r in xs)
def parse(s):return [int(v)for v in s.split()]
def run(record):
    start=cpu();log={}
    far=read(J/'phase70/adj/far4.json.gz')['checked']['rows']
    atlas=lines([n,*r[:6]]for n in(131,132)for r in read(J/f'phase64/census/atlas{n}.json.gz')['graphs'])
    B=data()
    fd=lines([i,*r]for i,r in enumerate(far))
    bd=str(len(B))+'\n'+lines([i,*r]for i,r in enumerate(B))
    ff=str(len(far))+'\n'+fd
    d100=subprocess.check_output([sys.executable,'-B',str(D/'d100.py')],text=True)
    with tempfile.TemporaryDirectory() as td:
        def step(f,s):
            proc=Path(td)/f
            subprocess.run(['g++','-O3','-march=native','-std=c++20',D/(f+'.cpp'),'-o',proc],check=True)
            r=subprocess.run([proc],input=s,capture_output=True,text=True,check=True)
            log[f]=[r.stdout.count('\n'),sha(r.stdout.encode()),r.stderr.strip()]
            print(f,log[f],round(cpu()-start,3),flush=True)
            return r.stdout
        cs=step('coarse',fd);C=list(map(parse,cs.splitlines()))
        exact=step('exact',d100+cs)
        arms=step('arm132',ff+atlas)
        refs={int(l.split()[0])for l in arms.splitlines()}
        cc=[sum(v.bit_count()for v in row[2:12]) for row in C]
        tables=[];hist=Counter()
        for row in exact.splitlines():
            i,code,sw,j,m=parse(row)
            z=cc[i]-82-m
            assert 0<=z<=2
            hist[z]+=1
            for ref in C[i][12:]:
                if z or ref in refs:tables.append([z,i,ref,code,sw,j])
        zero=step('zero',d100+str(len(arms.splitlines()))+'\n'+arms+lines(tables))
        assert not zero
        positive=build(C,tables)
        pos=list(map(parse,step('pos',bd+lines(positive)).splitlines()))
        mn=step('minor',bd+fd)
        minor=list(map(parse,step('minor2',bd+ff+mn).splitlines()))
        cases=list(terms(minor,pos,positive,B));assert len(cases)==20
        ck=dict(log=log,slack=sorted(hist.items()),tables=len(tables),positive=len(positive),cases=cases)
        verify(D/'geometry40.json.gz',ck,cpu()-start,record)
if __name__=='__main__':run('--record' in sys.argv)
