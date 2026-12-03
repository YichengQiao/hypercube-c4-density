from models import *
def run(p,record):
    t=cpu();near=loadrows(p)
    accepted={tuple(sorted(r['q'][:5]))for r in near if r['models']}
    edge=[physical(int(w,16),int(r['h'],16),r['q'])for r in near for w in r['models']]
    far=read(J/'phase70/adj/far4.json.gz')['checked']['rows']
    active=[i for i,r in enumerate(far) if tuple(sorted(85-sum(z.bit_count()for z in r[d:20:5]) for d in range(5)))in accepted]
    data=[f'{len(edge)} {len(active)}']
    data+=[' '.join(str(v)for e in g for v in e)for g in edge]
    data+=[' '.join(map(str,far[i]))for i in active]
    with tempfile.TemporaryDirectory()as temp:
        exe=Path(temp)/'solve'
        subprocess.run(['g++','-O3','-march=native','-std=c++20',D/'glue.cpp','-o',exe],check=True)
        ans=list(map(int,subprocess.check_output([exe],input='\n'.join(data).encode()).split()))
    ck=dict(near=len(edge),far=active,developed=ans[0],pairs=ans[1]);print(ck,cpu()-t)
    verify(D/f'glue{p}.json.gz',ck,cpu()-t,record)
if __name__=='__main__':run(int(sys.argv[1]),'--record'in sys.argv)


