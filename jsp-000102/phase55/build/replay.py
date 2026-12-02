import argparse
import collections
import gzip
import hashlib
import itertools
import json
import resource
import subprocess
import tempfile
import time
from pathlib import Path

HERE=Path(__file__).resolve().parent
ROOT=HERE.parents[1]
EDGES=[(u,u|(1<<i)) for u in range(256) for i in range(8) if not (u>>i&1)]
SQUARES=[]
for a,b in itertools.combinations(range(8),2):
    for u in range(256):
        if u>>a&1 or u>>b&1:continue
        y=u^(1<<a);z=u^(1<<b);w=y^(1<<b)
        SQUARES.append(((u,y),(u,z),(y,w),(z,w)))

def as_graph(ed):
    g=bytearray(256)
    for u,v in ed:
        b=u^v;assert 0<=u<v<256 and b.bit_count()==1 and not g[u]&b
        g[u]^=b;g[v]^=b
    return bytes(g)

def as_edges(g):
    for u,v in EDGES:
        assert bool(g[u]&(u^v))==bool(g[v]&(u^v))
    return frozenset((u,v) for u,v in EDGES if g[u]&(u^v))

def hist(ed):
    h=[0]*5
    for sq in SQUARES:h[sum(e in ed for e in sq)]+=1
    assert h[-1]==0
    return h

def code(path):
    return as_graph([tuple(map(int,row.split())) for row in path.read_text().splitlines()])

def physical(row,original):
    typ=row[0]; vals=list(map(int,row[1:]));g=bytearray(original);changes={}
    if typ=='S':
        _,_,corner,i,n,*rest=vals;b=1<<i;g[corner]^=b;g[corner^b]^=b
    else:
        assert typ=='W';_,_,n,*rest=vals
    for x,m in zip(rest[::2],rest[1::2]):
        delta=g[x]^m;g[x]=m;changes[x]=delta
        for i in range(8):
            if delta>>i&1:g[x^(1<<i)]^=1<<i
    ed=as_edges(g);assert len(ed)==n
    return bytes(g),ed

def verify_common(g):
    nbr=[set(x^(1<<i) for i in range(8) if g[x]>>i&1) for x in range(256)]
    assert all(len(nbr[a]&nbr[b])<=1 for a,b in itertools.combinations(range(256),2))

def controls(bin, book, tmp, record):
    best=code(ROOT/'phase47/geometry/control.edges');start_hist=hist(as_edges(best))
    assert start_hist[0]+start_hist[2]==53
    walk=[]
    for step in range(6):
        (tmp/'inputs').write_bytes(best);proposals=[]
        for shape in ('35','44','26','17'):
            run=subprocess.check_output([bin,tmp/'inputs',shape,'180',tmp/'candidates','normal'])
            for r in (tmp/'candidates').read_text().splitlines():
                if r.startswith('W '):proposals.append((int(r.split()[3]),shape,r.split()))
        if not proposals:break
        maximum=max(s for s,_,_ in proposals);trial={}
        for s,shape,row in proposals:
            if s!=maximum:continue
            g,ed=physical(row,best)
            if g in trial:continue
            h=hist(ed);trial[g]=(h[0]+h[2],h[0],shape,int(row[2]),h)
            if len(trial)==24:break
        best,detail=max(trial.items(),key=lambda a:(a[1][0],a[1][1],a[0]))
        verify_common(best)
        walk.append([maximum,*detail])
    ed=as_edges(best);h=hist(ed);verify_common(best)
    serialized=''.join(f'{a} {b}\n' for a,b in sorted(ed))
    if record:(HERE/'walk.edges').write_bytes(serialized.encode())
    else:assert (HERE/'walk.edges').read_text()==serialized
    # Create a legal 681-edge start whose known 682 target removes an exterior edge and adds two others.
    for gid in range(len(book)//256):
        orig=as_edges(book[gid*256:gid*256+256]);options=collections.defaultdict(list)
        for sq in SQUARES:
            missing=set(sq)-orig
            if len(missing)==1:options[next(iter(missing))].append(set(sq)&orig)
        matches=[(hole,paths) for hole,paths in sorted(options.items()) if len(paths)==2]
        if matches:hole,paths=matches[0];break
    assert len(paths)==2 and not paths[0]&paths[1]
    choices=[next(e for e in sorted(p) if not set(e)&set(hole)) for p in paths]
    defect=(orig-set(choices))|{hole};assert len(defect)==681;hist(defect)
    reduced=as_graph(defect);covers={}
    for mode,seed in [('erase',reduced),('spike',as_graph(orig-{min(orig)}))]:
        (tmp/'inputs').write_bytes(seed);count=0;first=None
        for shape in ('35','44'):
            subprocess.run([bin,tmp/'inputs',shape,'4000',tmp/'candidates',mode],check=True,capture_output=True)
            for line in (tmp/'candidates').read_text().splitlines():
                row=line.split()
                if row[0]!='S':continue
                count+=1
                if first is None:
                    g,ed=physical(row,seed);first=[shape,int(row[2]),int(row[3]),int(row[4]),len(ed),hist(ed)]
                    verify_common(g)
        assert count>0 and first[4]>=682
        covers[mode]=[count,first]
    broken=orig|set(SQUARES[0])
    try:hist(broken)
    except AssertionError:pass
    else:raise AssertionError('negative control')
    return dict(walk=walk,final_histogram=h,marked_repair=covers,excluded_edges=choices,inserted_edge=hole,repair_seed=gid,
                rejects_full_square=True)

def main():
    ap=argparse.ArgumentParser();ap.add_argument('--record',action='store_true');ap.add_argument('--cached-stats',type=Path);args=ap.parse_args()
    assert not args.cached_stats or args.record
    raw=gzip.decompress((ROOT/'phase51/anchor-audit/seedbook.gz').read_bytes())
    assert hashlib.sha256(raw).hexdigest()=='e5430716cc18bf0348323ba420783bccc940ce81388a18c0d6fce4f454ea3fcb'
    clock=time.monotonic();out={};cpu={}
    with tempfile.TemporaryDirectory() as dir:
        tmp=Path(dir);book=tmp/'book';book.write_bytes(raw)
        for b in ('interact','audit'):
            subprocess.run(['g++','-O3','-march=native',str(HERE/(b+'.cpp')),'-o',tmp/b],check=True)
        for shape in ('35','44'):
            for mode in ('normal','spike','erase'):
                key=shape+'-'+mode
                if args.cached_stats:
                    rows=(args.cached_stats/('c55-stat-'+key)).read_text();products=(args.cached_stats/('c55-out-'+key)).read_text()
                else:
                    rows=subprocess.check_output([tmp/'interact',book,shape,'4000',tmp/'log',mode],text=True)
                    products=(tmp/'log').read_text()
                assert not products;rows=[r.split() for r in rows.splitlines()]
                assert [int(r[0]) for r in rows]==list(range(894)) and all(r[2:5]==['682','0','0'] for r in rows)
                vals=[[int(x) for x in r[:-1]] for r in rows]
                fields=['boards','terminal_at_first_bound','charged_nodes','external_options','immediate_exclusions']
                out[key]={name:sum(r[i] for r in vals) for name,i in zip(fields,[1,5,6,7,8])}
                out[key]['per_seed_sha256']=hashlib.sha256(json.dumps(vals,separators=(',',':')).encode()).hexdigest()
                cpu[key]=sum(float(r[-1]) for r in rows)
        out['scope_boards']=sum(out[s+'-normal']['boards'] for s in ('35','44'))
        out['scope_single_exterior']=sum(out[s+'-'+mode]['external_options'] for s in ('35','44') for mode in ('spike','erase'))
        assert out['scope_single_exterior']==out['scope_boards']*512==166612992
        audit=subprocess.check_output([tmp/'audit',book],text=True).split()
        out['independent']=dict(zip(('base_boards','exterior_trials','deletion_trials','nodes'),map(int,audit[:4])))
        assert out['independent']['base_boards']==out['scope_boards']
        cpu['independent']=float(audit[-1])
        out['controls']=controls(tmp/'interact',raw,tmp,args.record)
    out=json.loads(json.dumps(out))
    if args.record:
        children=resource.getrusage(resource.RUSAGE_CHILDREN)
        cost=dict(main_process_cpu_s=time.process_time(),child_cpu_this_command_s=children.ru_utime+children.ru_stime,
                  wall_s=time.monotonic()-clock,peak_child_KiB=children.ru_maxrss,runs_cpu_s=cpu,
                  primary_reused_from_separate_full_run=bool(args.cached_stats))
        (HERE/'receipt.json').write_text(json.dumps({'checked':out,'cost':cost},indent=2)+'\n')
    else:assert json.loads((HERE/'receipt.json').read_text())['checked']==out
    print(out['scope_single_exterior'],out['independent'],out['controls']['walk'])
if __name__=='__main__':main()
