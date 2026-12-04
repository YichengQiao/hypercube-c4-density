"""Select groups in one physical frame and replay exact, bounded placement decisions."""
from run2 import *
def model(d):
 G,F=setup()
 x=json.load(gzip.open(T/'input.gz'))['checked']
 assert F==x['labels']
 m,b,cs,L=data(d,2,x['pre'])
 pp=[]
 for i,line in enumerate(x['active'].splitlines()):
    u,*v=map(int,line.split());assert u==i and len(set(v))==len(v)
    pp.append({j:m[j][6][2:]for j in v})
 assert len(pp)==len(F)
 parts=[]
 j=0
 for group in G.values():
    inds=set(range(j,j+len(group)));j+=len(group)
    while inds:
       p=min(inds);inds.remove(p)
       ids=[p];parts.append(ids)
       while inds and len(ids)<4:
          def cost(k):
             diff=max((F[k]^F[i]).bit_count()for i in ids)
             touch=sum(len({tuple(cs[i][0][a])for i in ids+[k]})>1 for a in range(4))
             return (diff,touch,k)
          worst,touch,k=min(map(cost,inds))
          if worst>2:break
          ids.append(k);inds.remove(k)
 p=m,b,cs,L,pp,F
 assert sorted(i for ids in parts for i in ids)==list(range(215))
 search.clusters=lambda _: (v for v in parts if any(pp[k]for k in v))
 plans=search.plans(p)
 print(len(parts),'groups',len(plans),'active plans',sum(x['arrays']for x in plans.values()),'arrays',flush=True)
 return p,plans
def main(d,a):
 t=cpu()
 p,ps=model(d)
 plan=T/'plans.json'
 if not plan.exists()and a.record: plan.write_text(json.dumps(ps,indent=1)+'\n')
 assert json.loads(plan.read_text())==ps
 if a.plans:return
 src=tight.source()
 if not a.summary:old.compile(d,src)
 tight.group()
 sweep.HERE=T
 pending=[]
 for code,r in ps.items():
    if a.record and cpu()-t>a.cpu-9:break
    if a.ids and int(code)not in a.ids:continue
    if sweep.run(d,p,r,int(code),src,a,t):pending.append(int(code))
 print('open',pending,'cpu',cpu()-t,flush=True)
 if not a.record and not a.summary:assert not pending
if __name__=='__main__':
 if not __debug__:raise ValueError
 p=argparse.ArgumentParser()
 p.add_argument('--ids',nargs='+',type=int)
 p.add_argument('--cpu',type=int,default=180)
 p.add_argument('--limit',type=int,default=10000000)
 for k in ['record','summary','retry','split','plans']:
    p.add_argument('--'+k,action='store_true')
 a=p.parse_args()
 with tempfile.TemporaryDirectory()as tmp:main(Path(tmp),a)
