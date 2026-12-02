"""Exact eight-addition facets, all relative A isometries, and all one-square lifts."""
import argparse,collections,gzip,hashlib,json,resource,subprocess,sys,tempfile,time
from pathlib import Path
from critical import matching,variants
HERE=Path(__file__).resolve().parent;J=HERE.parents[1]
sys.path.insert(0,str(J/'phase56/layers-a'));import pool
sys.path.insert(0,str(J/'phase53/glue'));from physical import hist,optimum,edges

def sha(z):return hashlib.sha256(z).hexdigest()
def word(edges):
    b=bytearray(128)
    for x,y in edges:b[x]|=x^y;b[y]|=x^y
    return bytes(b)
def lists(graph,side):return {(x-128*side,y-128*side) for x,y in graph if x>>7==y>>7==side}
def pairs(e):return e//8,(e//8)^(1<<(e%8))
def save(p,x,record):
    if record:p.write_bytes(x)
    else:assert p.read_bytes()==x,p.name
def audit7(g):
    assert len(g)==299 and all(0<=x<y<128 and (x^y).bit_count()==1 for x,y in g)
    for x in range(128):
        for i in range(7):
            if x>>i&1 or (x,x^1<<i) not in g:continue
            for j in range(i):
                if x>>j&1:continue
                z=x^1<<j;y=x^1<<i
                assert not {(x,z),(z,z^1<<i),(y,y^1<<j)}<=g
def delta(G):
    return [sum((x^y)==1<<d for x,y in G) for d in range(8)]
def counts(c):return [[list(k) if isinstance(k,tuple) else k,n] for k,n in sorted(c.items())]
def run(record):
    clk=time.perf_counter();seedfile=J/'phase56/formal/A-one-square.edges';raw=seedfile.read_bytes();near={tuple(map(int,l.split())) for l in raw.splitlines()}
    assert len(near)==683 and hist(near)==[0,295,6,1490,1]
    donor=[lists(near,s) for s in (0,1)];terminal=[];classes=[];source_queue=[];receipt={'input_sha256':sha(raw)}
    with tempfile.TemporaryDirectory() as tmp:
        t=Path(tmp);subprocess.run(['g++','-O3','-std=c++20','-mpopcnt',HERE/'local.cpp','-o',t/'local'],check=True)
        for s in (0,1):
            data=subprocess.check_output([t/'local','8',str(s),'220000000'],input=raw);lines=data.splitlines();head=lines[0].decode().split()
            assert head[0]=='COMPLETE';m=collections.Counter();ls=[];keep=[]
            for line in lines[1:]:
                a,d,*es=map(int,line.split());assert a==d and len(es)==a+d and len(set(es))==len(es)
                added=set(map(pairs,es[:a]));removed=set(map(pairs,es[a:]))
                assert added.isdisjoint(donor[s]) and removed<=donor[s]
                g=donor[s]-removed|added;audit7(g);m[a]+=1;ls.append(g);keep.append([es[:a],es[a:]])
            assert len({word(g) for g in ls})==len(ls)==int(head[-1]);terminal.append(ls)
            save(HERE/f'facet-{s}.json',(json.dumps(keep,separators=(',',':'))+'\n').encode(),record)
            classes.append(dict(side=s,search_nodes=int(head[3]),pruned=int(head[4]),gains_by_additions=counts(m),states=len(ls),log_sha256=sha(data)))
        receipt['facets']=classes
        hist_all=collections.Counter();hist_a=collections.Counter()
        for a in terminal[0]:
            for b in terminal[1]:
                nu=len(matching(a&b));n=726-nu;hist_all[n]+=1
                if sorted(x+y for x,y in zip(delta(a)[:7],delta(b)[:7]))==[85]*6+[88]:hist_a[n]+=1
        receipt['unaltered_coordinates']={'all':counts(hist_all),'A':counts(hist_a)}
        _,oldall,inputhash=pool.source();pn,newhash=pool.new_facets(t);previous=set(oldall)|pn.keys();assert len(previous)==11115
        canon=[]
        for ls in terminal:
            b=subprocess.check_output([t/'canon'],input=b''.join(word(g) for g in ls))
            c=[b[j:j+128] for j in range(0,len(b),128)];canon.append(c)
        assert len(set(canon[0]+canon[1]))==sum(map(len,canon))
        extra=sorted(set(canon[0]+canon[1])-previous);old299=sorted(g for g in previous if sum(v.bit_count() for v in g)==598)
        for group in canon:
            source_queue.append(dict(total=len(group),outside_old_8254=len(set(group)-set(oldall)),outside_pool_11115=len(set(group)-previous)))
        receipt['orbit_comparison']=dict(known=len(previous),known_weight299=len(old299),by_facet=source_queue,distinct_new=len(extra),
                                        original_hashes=inputhash|{'stage54-new.json':newhash},extra_sha256=sha(b''.join(extra)))
        # All 56-stage 299+299 critical pairs remain relevant to one-square graphs, even at the incumbent.
        words=old299+extra;banks=[pool.bank(g) for g in words]
        base=J/'phase56/layers-a/pool.cpp';src=base.read_text().replace('#include "../../phase19/layers_audit/self.cpp"',
                                                              '#include "'+str(J/'phase19/layers_audit/self.cpp')+'"')
        needle='Matcher m;int nu=m.value(b[a],z?odd:even,r.nu);if(nu>=r.nu)continue;'
        assert src.count(needle)==1
        insert=r'''Matcher m;int nu=m.value(b[a],z?odd:even,std::max(45,r.nu));
       if(nu<=44){std::cout<<"CRIT "<<nu<<" "<<a<<" "<<v<<" "<<heavy<<" "<<(gray|((z^(std::popcount(gray)&1))<<6));
        for(int i:act.dir)std::cout<<" "<<i;std::cout<<"\n";}
       if(nu>=r.nu)continue;'''
        (t/'pool.cpp').write_text(src.replace(needle,insert))
        subprocess.run(['g++','-O3','-std=c++20','-mpopcnt',t/'pool.cpp','-o',t/'scan'],check=True)
        inp=[f'{len(words)} {len(old299)}',*[' '.join(map(str,row)) for row in banks]]
        rawout=subprocess.check_output([t/'scan'],input=('\n'.join(inp)+'\n').encode())
        counted=pool.count(banks,len(old299))
        res=[];critical=[];dh=collections.Counter();winner=None
        for line in rawout.splitlines():
            if line.startswith(b'CRIT '):
                nu,ai,bi,heavy,shift,*p=map(int,line.split()[1:]);A=edges(words[ai]);B=edges(words[bi])
                v=[shift^sum((x>>i&1)<<p[i] for i in range(7)) for x in range(128)]
                B={tuple(sorted((v[x],v[y]))) for x,y in B}
                assert len(matching(A&B))==nu<=44
                if nu<=43:
                    G,match=optimum(A,B);assert hist(G)[4]==0 and len(G)>=683
                    out=b''.join(f'{x} {y}\n'.encode() for x,y in sorted(G));save(HERE/'solution.edges',out,record)
                    raise RuntimeError('Verified solution in solution.edges')
                heights=collections.Counter()
                for e,I in variants(A,B):
                    G=A|{(128+x,128+y) for x,y in B}|{(x,x+128) for x in I}
                    z=hist(G);assert len(G)==683 and sorted(delta(G))==[85]*7+[88] and z[4]==1
                    D=z[0]+z[2]+z[4];heights[D]+=1;dh[D]+=1
                    if not winner or D>winner[0]:winner=(D,G,ai,bi,heavy,p,shift,z)
                critical.append([ai,bi,heavy,shift,p,counts(heights)])
            else:
                w,n,choices,poses,nu,i,j,shift,heavy,*p=map(int,line.split())
                assert w==299 and counted.pop((w,n))==poses
                res.append(dict(new_layers=n,marked_pairs=choices,alignments=poses,minimum_matching=nu,maximum=726-nu))
        assert not counted and winner
        save(HERE/'critical.json',(json.dumps(critical,separators=(',',':'))+'\n').encode(),record)
        D,G,*config=winner;serialized=b''.join(f'{x} {y}\n'.encode() for x,y in sorted(G))
        save(HERE/'one-square.edges',serialized,record)
        receipt['permuted']=dict(pools=[len(old299),len(extra)],strata=res,matching44_placements=len(critical),one_square_D=counts(dh),
                          max_D=D,one_square_witness=config,witness_sha256=sha(serialized))
        prior=J/'phase56/layers-a/pool.json'
        earlier=json.loads(prior.read_bytes())['groups']
        assert sum(r['placements'] for r in earlier if r['weight']==299)==res[0]['alignments']
        assert all(r['total']<=681 for r in earlier if r['weight']!=299)
        receipt['combined_with_stage56']=dict(classes=len(previous)+len(extra),
            placements=sum(r['placements'] for r in earlier)+sum(x['alignments'] for x in res if x['new_layers']),
            old_pool_receipt_sha256=sha(prior.read_bytes()),one_square_count_in_representative_positions=sum(dh.values()))
    receipt=json.loads(json.dumps(receipt))
    f=HERE/'complete.json'
    if record:
        c=dict(cpu_s=sum(sum(resource.getrusage(r)[:2]) for r in (resource.RUSAGE_SELF,resource.RUSAGE_CHILDREN)),
               wall_s=time.perf_counter()-clk,peak_rss_kib=max(resource.getrusage(r).ru_maxrss for r in (resource.RUSAGE_SELF,resource.RUSAGE_CHILDREN)))
        f.write_text(json.dumps(dict(checked=receipt,cost=c),indent=2)+'\n')
    else:assert receipt==json.loads(f.read_bytes())['checked']
    print(receipt['facets'],receipt['permuted'])
if __name__=='__main__':run('--record' in sys.argv)
