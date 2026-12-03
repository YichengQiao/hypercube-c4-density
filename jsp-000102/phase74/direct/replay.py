from bank import *
import sys
def run(o):
 def get(n):return json.loads((D/(n+'.json')).read_text())['checked']
 def call(name,*args):subprocess.run([sys.executable,'-B',str(D/(name+'.py')),*map(str,args)],check=True)
 r=get('out1');assert [v[1:9]for v in r['rows']]==get('../equality/pairs0-421')['by_quota']
 rows=get('../equality/add')['rows']
 assert get('transport')['rows']==[[37]+r[:7]+r[9:11]for r in rows]
 far=[get('left'+str(i)) for i in [0,3,5,6,8,10]]
 totals=[sum(v['size']for v in far),*map(sum,zip(*(v['sums']for v in far)))]
 assert totals==[110854,51511949,1040790,0]
 assert all(not r['missing']for r in far+[get('far'),get('far129')])
 print(totals,flush=True)
 if o.ledger:return
 call('marked')
 if o.marks or o.geometry or o.full:
    for k in [130,131,132]:call('othermarks',k)
    call('othermarks',130,'--high')
 if not(o.geometry or o.full):return
 with tempfile.TemporaryDirectory()as temp:
    p=Path(temp)
    call('run','--work',p)
    call('export',p)
    if o.exact is None:
        call('../equality/pairs','--out',p/'pair_ids')
        call('../equality/add',p/'pair_ids',p/'left')
        o.exact=p/'left-exact'
    call('transport',p,o.exact)
    if o.full:
       small=['--ptx',o.ptx/'check.ptx','--include',o.include]if o.ptx else []
       big=['--ptx',o.ptx/'wide.ptx','--include',o.include]if o.ptx else []
       if not o.join3:
           call('../near129/join',p,'3')
           o.join3=p/'join3.txt'
       call('far',p,*small,'--timeout',o.cap)
       call('far',p,*small,'--join3',o.join3,'--timeout',o.cap)
       call('left',p,o.exact,*big,'--cap',o.cap)
if __name__=='__main__':
 p=argparse.ArgumentParser();p.add_argument('--exact',type=Path);p.add_argument('--join3',type=Path);p.add_argument('--ptx',type=Path)
 p.add_argument('--ledger',action='store_true');p.add_argument('--geometry',action='store_true');p.add_argument('--full',action='store_true')
 p.add_argument('--cap',type=int,default=1300)
 p.add_argument('--marks',action='store_true')
 p.add_argument('--include',default='/mnt/c/Program Files/NVIDIA GPU Computing Toolkit/CUDA/v12.4/include')
 run(p.parse_args())
