from front import *
import itertools
def chart(root):
    lines=[]
    for ti,(tri,cells) in enumerate(zip(L.triples,L.chart(roots[root]))):
        goal=sum(43 if a<3 else 39 for a in tri)+85
        lines.append(str(goal))
        for w,p,where,mp in cells:
            lines.append(' '.join(map(str,(w,*where,*mp,*caps[w]))))
    from extension import edge
    rows=[]
    for a,b in itertools.combinations(range(8),2):
        for x in range(256):
            if x&(1<<a|1<<b):continue
            q=[edge(root,x,a),edge(root,x,b),edge(root,x^(1<<a),b),edge(root,x^(1<<b),a)]
            if any(v is False for v in q):continue
            hm=sum(1<<(-v-1) for v in q if type(v) is int and v<0)
            vs=[v-65 for v in q if type(v) is int and v>0]
            rows.append(' '.join(map(str,(hm,len(vs),*vs))))
    lines+=[str(len(rows)),*rows]
    return '\n'.join(lines)+'\n'
def execute(ids,depth,limit,nodes,sample,save,prior=None,mixed=0):
    st=cost();checked={}
    with tempfile.TemporaryDirectory() as tmp:
        exe=Path(tmp)/'filter'
        sp.run(['g++','-O3','-std=c++20','-march=native','-include','cinttypes','-Wno-return-type',D/'fast.cpp','-o',exe],check=True)
        for i in ids:
            cc=cases(i)
            indices=list(range(len(cc))) if prior is None else [int(l.split()[0]) for l in gzip.decompress((D/f'fast-{i}-{prior}.txt.gz').read_bytes()).splitlines()]
            if sample:indices=indices[:sample]
            sel=[cc[k] for k in indices];tick=cost()
            data=(chart(i)+''.join(f'{k} {h} {n} {g}\n' for k,(h,n,g) in zip(indices,sel))).encode()
            out=sp.run([exe,str(depth),str(limit),str(nodes),str(mixed)],input=data,capture_output=True,check=True)
            raw=out.stdout;stats=list(map(int,out.stderr.split()));assert stats[0]==len(sel)
            name=f'fast-{i}-{depth}-{limit}-{nodes}-{sample}'+('-mix' if mixed else '');rm=D/(name+'.txt.gz')
            if save:rm.write_bytes(gzip.compress(raw,mtime=0))
            else:assert gzip.decompress(rm.read_bytes())==raw
            value=dict(root=i,prior=prior,mixed=mixed,given=len(sel),labels=sum(r[1] for r in sel),output=len(raw.splitlines()),
                unchanged_labels=stats[4],histogram=stats[5:],nodes=stats[1],max_nodes=stats[2],tables=stats[3],
                tail_sha256=hashlib.sha256(raw).hexdigest(),depth=depth,threshold=limit,node_limit=nodes)
            commit(name,value,meter(tick),save);print(value,meter(tick),flush=True)
    print('aggregate cpu',cost()-st,flush=True)
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('roots',nargs='+',type=int);p.add_argument('--depth',type=int,default=2);p.add_argument('--slack',type=int,default=2);p.add_argument('--nodes',type=int,default=100);p.add_argument('--sample',type=int,default=0);p.add_argument('--prior');p.add_argument('--mixed',action='store_true');p.add_argument('--record',action='store_true')
    a=p.parse_args();execute(a.roots,a.depth,a.slack,a.nodes,a.sample,a.record,a.prior,int(a.mixed))
