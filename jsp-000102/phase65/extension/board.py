from reduce import *
from pysat.card import CardEnc,EncType
from pysat.solvers import Glucose4
from hashlib import sha256
import argparse
def opts(root,records):
    keys=set()
    for hs,n,gap,y,no in records:
        for goal,g,terms in ts(root,int(hs,16),2):
            keys.update((w,h,0) for w,h,p,mp in terms)
    return tables(keys)
def data(root):
    return json.loads(gzip.decompress((D/f'reduce{root}.json.gz').read_bytes()))['checked']['survivors']
def formulate(root,row,dic,wordmap):
    hs,n,mg,y,nx=row;h=int(hs,16);yes=int(y,16);no=int(nx,16)
    maps=primary.layout(roots[root]);tight=[];parts=[]
    for l,(tri,cs) in enumerate(zip(L.triples,L.chart(roots[root]))):
        specs=[(w,L.bit8(h,where),p) for w,p,where,mp in cs]
        goal=tuple(43 if x<3 else 39 for x in tri)+(85,)
        gap=sum(caps[w][m] for w,m,p in specs)-sum(goal)
        if gap==0:tight.append((l,specs,goal))
        if gap<=2:parts.append((l,gap,specs))
    nvar,clauses=primary.formula(root,h,roots[root],(yes,no),tight,wordmap,maps)
    for l,gap,sp in parts:
        deficit=[]
        for j,(w,m,p) in enumerate(sp):
            mp=maps[l][j];tab=dic[w,m];y=local(yes,mp);f=local(no,mp)
            pick=tab.allowed(y,f)
            if not pick:
                gap-=1;continue
            if not gap and l in {a for a,r,g in tight}:continue
            nvar+=1;bad=nvar;deficit.append(bad)
            zs,os=tab.forces(pick,y,f)
            for r in range(40):
                if (zs|os)>>r&1:clauses.append([bad,(mp[r]+1)*(1 if zs>>r&1 else -1)])
            if pick.bit_count()<=48:
                sels=[]
                while pick:
                    q=(pick&-pick).bit_length()-1;pick&=pick-1
                    word=wordmap[w,m][q];nvar+=1;sels.append(nvar)
                    for r in range(40):
                        if not (y|f)>>r&1:clauses.append([-nvar,(mp[r]+1)*(1 if word>>r&1 else -1)])
                clauses.append([bad,*sels])
        if gap<0:clauses.append([]);continue
        if gap<len(deficit):
            cs=CardEnc.atmost(deficit,gap,top_id=nvar,encoding=EncType.seqcounter)
            clauses.extend(cs.clauses);nvar=max(nvar,cs.nv)
    return nvar,clauses
def run(root,start,count,limit,record):
    t=cost();recs=data(root);dd,words=opts(root,recs);out=[]
    for j in range(start,min(start+count,len(recs))):
        n,cs=formulate(root,recs[j],dd,words);buf=(f'p cnf {n} {len(cs)}\n'+''.join(' '.join(map(str,c))+' 0\n' for c in cs)).encode()
        with Glucose4(bootstrap_with=cs,with_proof=True) as sol:
            sol.conf_budget(limit);ans=sol.solve_limited();cons=sol.accum_stats()['conflicts']
            raw=('\n'.join(sol.get_proof())+'\n').encode() if ans is False else b''
            if ans:
                from extension import elist,audit_edges
                z={v for v in sol.get_model() if 0<v<=512};h=int(recs[j][0],16);y=int(recs[j][3],16);no=int(recs[j][4],16)
                slots={v+64 for v in z if not ((y|no)>>(v-1)&1)}|{k+65 for k in range(512) if y>>k&1}|{k+1 for k in range(64) if h>>k&1}
                edges=elist(root,slots);ns,fc=audit_edges(edges);assert len(edges)==683 and fc[4]==0
                (D/'physical683.json').write_text(json.dumps(edges));raise RuntimeError('physical 683')
        if raw:
            with tempfile.TemporaryDirectory() as td:
                wd=Path(td);(wd/'f').write_bytes(buf);(wd/'p').write_bytes(raw)
                chk=sp.run([os.environ['CHECKER'],'f','p','-C','-l','trim'],cwd=wd,capture_output=True);assert b's VERIFIED' in chk.stdout
                proof=gzip.compress((wd/'trim').read_bytes() if (wd/'trim').exists() else b'0\n',mtime=0)
                dest=D/f'r{root}-{j:03}.drat.gz'
                if record:dest.write_bytes(proof)
                elif dest.exists():assert gzip.decompress(dest.read_bytes())==gzip.decompress(proof)
        out.append([j,recs[j][0],n,len(cs),sha256(buf).hexdigest(),cons,ans,len(raw)])
    print(out,str(cost()-t),flush=True)
    if record:(D/f'pilot-{root}-{start}-{count}.json').write_text(json.dumps(out)+'\n')
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--root',type=int,default=17);p.add_argument('--start',type=int,default=0);p.add_argument('--count',type=int,default=3);p.add_argument('--limit',type=int,default=1500);p.add_argument('--record',action='store_true');a=p.parse_args()
    run(a.root,a.start,a.count,a.limit,a.record)
