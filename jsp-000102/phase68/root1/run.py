"""Rebuild the fixed-root geometric search and the two exact levels of each minimum-slack cell."""
import argparse, gzip, hashlib, json, os, subprocess, sys, tempfile
from pathlib import Path
HERE=Path(__file__).resolve().parent
J=HERE.parents[1]
sys.path.insert(0,str(J/'phase67/root1'))
from common import cost,meter,fast
def physical_rows():
    raw=gzip.decompress((J/'phase67/root1/remaining-after4.txt.gz').read_bytes())
    assert hashlib.sha256(raw).hexdigest()=='3ed48a5c48b30562799adba819d5b6a9d8f3f422b5596e1872b698c60b33d90e'
    rows=[(int(j),int(h,16),int(n),int(g)) for r,j,h,n,g in (s.split() for s in raw.splitlines()) if r==b'1']
    assert len(rows)==1865 and sum(x[2] for x in rows)==3708
    return rows
def source():
    src=(J/'phase66/affine/fast.cpp').read_text()
    def edit(x,y):
        nonlocal src
        assert src.count(x)==1
        src=src.replace(x,y)
    edit('"../../phase64/censuscheck/conditional.cpp"','"'+str(J/'phase64/censuscheck/conditional.cpp')+'"')
    edit('bool propagate(Board', (HERE/'one.inc').read_text()+'\nbool propagate(Board')
    edit('if(old.yes==s.yes','if(!nearRefine(s,force))return false;\n  if(old.yes==s.yes')
    edit('order.clear();int lowest','active_holes=h;order.clear();int lowest')
    edit('fprintf(stderr,"%lld %lld', 'fprintf(stderr,"%lld %lld %zu ",level_calls,contradictions,levels.size());\n fprintf(stderr,"%lld %lld')
    return src
def run(a):
    start=cost();inputs=physical_rows()
    rows=[r for r in inputs if r[-1]==1]
    if a.prior:
        gone=set()
        for name in a.prior:
            gone.update(json.loads((HERE/(name+'.json')).read_bytes())['checked']['closed'])
        rows=[r for r in rows if r[0] not in gone]
    if a.count:rows=rows[:a.count]
    name=a.name
    with tempfile.TemporaryDirectory() as td:
        p=Path(td);e=p/'solve';cc=p/'search.cpp';cc.write_text(source())
        subprocess.run(['g++','-std=c++20','-O3','-march=native','-Wno-return-type','-include','cinttypes',cc,'-o',e],check=True)
        data=(fast.chart(1)+''.join(' '.join(map(str,r))+'\n' for r in rows)).encode()
        out=subprocess.run([e,str(a.depth),str(a.tol),str(a.nodes),str(a.mixed)],input=data,capture_output=True,check=True)
        stats=list(map(int,out.stderr.split()))
        rem=set(int(l.split()[0]) for l in out.stdout.splitlines())
    closed=[r[0] for r in rows if r[0] not in rem]
    data=dict(count=len(rows),depth=a.depth,tolerance=a.tol,nodes_limit=a.nodes,mixed=a.mixed,
        closed=closed,closed_labels=sum(r[2] for r in rows if r[0] not in rem),open=sorted(rem),
        level_calls=stats[0],level_contradictions=stats[1],cell_types=stats[2],visited=stats[4],max_visited=stats[5])
    receipt=HERE/(name+'.json')
    if a.record:receipt.write_text(json.dumps(dict(checked=data,cost=meter(start)),separators=(',',':'))+'\n')
    else:assert json.loads(receipt.read_bytes())['checked']==data
    print(name,'tested',len(rows),'closed',len(closed),'labels',data['closed_labels'],'nodes',stats[4],meter(start),flush=True)
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('name');p.add_argument('--count',type=int,default=0);p.add_argument('--depth',type=int,default=0)
    p.add_argument('--tol',type=int,default=6);p.add_argument('--nodes',type=int,default=100);p.add_argument('--mixed',type=int,default=2)
    p.add_argument('--prior',nargs='+');p.add_argument('--record',action='store_true');run(p.parse_args())
