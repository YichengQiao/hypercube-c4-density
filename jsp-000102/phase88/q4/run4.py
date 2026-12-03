"""Full replay of chosen components. --summary verifies receipts only."""
from search import *
import argparse
import tight
def main(d):
 p=argparse.ArgumentParser()
 p.add_argument('codes',nargs='*',type=int)
 p.add_argument('--cpu',type=int,default=200)
 p.add_argument('--limit',type=int,default=120000000)
 p.add_argument('--split',action='store_true')
 p.add_argument('--retry',action='store_true')
 g=p.add_mutually_exclusive_group();g.add_argument('--record',action='store_true')
 g.add_argument('--summary',action='store_true')
 a=p.parse_args()
 assert 0<a.limit<2**31-1
 t=cpu()
 params=getp(d);ps=json.loads((HERE4/'plans.json').read_text())
 sweep.HERE=HERE4
 assert sorted(i for m in ps.values()for i in m['ids'])==list(range(184))
 codes=a.codes or list(map(int,ps))
 pending=[];split=a.split
 last=None
 tight.group()
 for k in codes:
    if a.record and cpu()-t>a.cpu-7:break
    src=tight.worker(k)
    if not a.summary and src!=last:old.compile(d,src)
    last=src
    a.split=split or sum(ps[str(k)]['cost'])>80000
    if sweep.run(d,params,ps[str(k)],k,src,a,t):pending.append(k)
 print('cpu',cpu()-t,'open groups',pending,flush=True)
 if not a.record:assert not pending
if __name__=='__main__':
 if not __debug__:raise ValueError()
 with tempfile.TemporaryDirectory()as d:main(Path(d))
