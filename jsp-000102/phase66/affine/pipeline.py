"""Run disjoint, bounded exhaustive splits. Unresolved leaves stay on the next ledger."""
from fast import *
STAGES=[(2,2,100,0),(5,6,500,1),(12,8,3200,1),(20,10,65000,1),(20,12,125000,2),(32,8,140000,3)]
def run(ids,save,stop=4,first=0):
    begin=cost()
    with tempfile.TemporaryDirectory() as tmp:
        exe=Path(tmp)/'search'
        sp.run(['g++','-O3','-std=c++20','-march=native','-include','cinttypes','-Wno-return-type',D/'fast.cpp','-o',exe],check=True)
        for root in ids:
            start=cost();rows=cases(root);left=list(range(len(rows)));steps=[]
            if first:
                old=json.loads((D/f'closed{root}.json').read_bytes());steps=old['checked']['steps'][:first]
                assert len(steps)==first
                tail=gzip.decompress((D/f'tail{root}-{first-1}.gz').read_bytes())
                assert len(tail.splitlines())==steps[-1]['outputs'] and hashlib.sha256(tail).hexdigest()==steps[-1]['tail_sha256']
                left=[int(r.split()[0]) for r in tail.splitlines()]
            base=chart(root)
            for k,(depth,slack,nodes,mixed) in enumerate(STAGES[:stop]):
                if k<first:continue
                t=cost()
                data=(base+''.join(f'{ind} {rows[ind][0]} {rows[ind][1]} {rows[ind][2]}\n' for ind in left)).encode()
                res=sp.run([exe,str(depth),str(slack),str(nodes),str(mixed)],input=data,capture_output=True,check=True)
                raw=res.stdout;stat=list(map(int,res.stderr.split()));seen=[]
                for ln in raw.splitlines():
                    j,h,n,g=ln.split();j=int(j);assert rows[j]==(int(h,16),int(n),int(g));seen.append(j)
                assert set(seen)<=set(left) and len(seen)==len(set(seen)) and stat[0]==len(left)
                out=D/f'tail{root}-{k}.gz'
                if save:out.write_bytes(gzip.compress(raw,mtime=0))
                else:assert raw==gzip.decompress(out.read_bytes())
                stage=dict(stage=k,depth=depth,max_slack=slack,node_limit=nodes,mixed=mixed,inputs=len(left),
                    outputs=len(seen),output_labels=stat[4],nodes=stat[1],peak_nodes=stat[2],optimal_tables=stat[3],
                    tail_sha256=hashlib.sha256(raw).hexdigest())
                steps.append(stage);left=seen;print(root,k,stage['inputs'],'to',len(seen),round(cost()-t,3),'cpu',flush=True)
                if not left:break
            ck=dict(root=root,labels=sum(z[1] for z in rows),orbits=len(rows),steps=steps,remaining=len(left),ledger=hashlib.sha256((D/f'root{root}.gz').read_bytes()).hexdigest())
            stats=meter(start)
            if first and save:stats['cpu_s']+=old['cost']['cpu_s']
            if not save and root==1:
                old=json.loads((D/'closed1.json').read_bytes())['checked']
                for k,stage in enumerate(old['steps']):
                    assert all(ck['steps'][k].get(key)==value for key,value in stage.items())
                assert {k:v for k,v in ck.items() if k!='steps'}=={k:v for k,v in old.items() if k!='steps'}
            else:commit(f'closed{root}',ck,stats,save)
            print('root',root,meter(start),flush=True)
    print('total',meter(begin),flush=True)
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('roots',type=int,nargs='+');p.add_argument('--record',action='store_true');p.add_argument('--stop',type=int,default=4)
    p.add_argument('--first',type=int,default=0)
    v=p.parse_args();run(v.roots,v.record,v.stop,v.first)
