"""Exact conditional splitting of the nonnegative six-root four-face price."""
from fractions import Fraction as Q
from pathlib import Path
from zipfile import ZipFile
import json,sys
HERE=Path(__file__).resolve().parent
J=HERE.parents[1]
sys.path.insert(0,str(J/'phase46/high'))
import overlap
import moment  # Preload the phase-46 module used by the optional fit helper.
from importlib.util import module_from_spec,spec_from_file_location
flag_spec=spec_from_file_location('priced_flags',J/'phase46/high/flags.py')
flag_module=module_from_spec(flag_spec);flag_spec.loader.exec_module(flag_module)
fit=flag_module.fit
def read(p):return json.loads(p.read_bytes())
def ingredients():
    active=overlap.ticket_info()
    idx=read(J/'phase46/high/overlap.json')['checked']['patterns'];assert [r[0] for r in idx]==[h for h,_,_ in active]
    normal,prices=overlap.lookup(active)
    old=read(J/'phase45/high/transfer.json')['checked']
    K=Q(read(J/'phase19/stability/final.json')['K'])
    core=read(J/'phase18/final/final.json')
    C=Q(core['total_C'])-Q(core['seven_C']);M=Q(core['total_M'])
    T=Q(old['old_slope']);D=old['D'];B=old['B']
    I=Q(read(J/'phase11/latest/.cache/asymptotic/delta.json')['inter'],32*2**46)
    with ZipFile(J/'phase11/latest/.cache/asymptotic-certificate.zip') as z:s=json.loads(z.read('local.json'))['slope']
    d=D-T*s+K*M;N=B+T*I-K*C
    means=[]
    for (h,x,a),(_,adj),row in zip(active,idx,prices,strict=True):
        hist=[]
        for q in range(14):
            vals=[p for n,p in zip(normal,row) if n>>q&1]
            assert len(vals)==60
            p6=2*sum(min(80000000000000,p>>40) for p in vals)
            hist.append((h+'-'+str(q),sum(vals),p6))
        opts=[b for b in range(1<<14) if not any(b>>q&1 and b&~(adj[q]|1<<q) for q in range(14))]
        means.append((h,x,a,hist,opts))
    return means,(T,K,d,N,Q(old['unused_slope_denominator']),Q(old['unused_slope_intercept']))
def face_counts(data):
    es=[(x,x|1<<i) for i in range(7) for x in range(128) if not x>>i&1]
    projections=[[i for i,(x,y) in enumerate(es) if x>>j&1==b and y>>j&1==b] for j in range(7) for b in (0,1)]
    return [[sum(int(h,16)>>k&1 for k in p) for p in projections] for h,_,_,_,_ in data]
