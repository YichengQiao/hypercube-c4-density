from common import *
from cuts4 import input_tables
def run(save,tree=False):
    t=cost();rs=[r for r in front() if r[-1]==4]; keys=set();jobs=[]
    for j,h,n,g in rs:
        parts=[]
        for tri,cc in zip(L.triples,L.chart(roots[1])):
            local=[(w,L.bit8(h,loc),mp[24:]) for w,p,loc,mp in cc]
            slack=sum(caps[w][m] for w,m,mp in local)-85-sum(43 if i<3 else 39 for i in tri)
            if slack<=9:parts.append((slack,local));keys.update((w,m) for w,m,mp in local)
        jobs.append((j,parts))
    order=sorted(keys);idx={key:j for j,key in enumerate(order)};tables=input_tables(keys)
    desc=[str(len(keys)),str(len(rs))]
    for j,parts in jobs:
        desc.append(f'{j} {len(parts)}')
        for s,terms in parts:
            desc.append(str(s))
            for w,m,mp in terms:desc.append(' '.join(map(str,(idx[w,m],caps[w][m],*mp))))
    with tempfile.TemporaryDirectory() as tmp:
        td=Path(tmp);f=td/'scores';e=td/'pair';f.write_bytes(b''.join(tables[k] for k in order))
        sp.run(['g++','-O3','-std=c++20','-march=native','-Wno-unused-result','-Wno-return-type',HERE/('tree.cpp' if tree else 'pair.cpp'),'-o',e],check=True)
        out=sp.check_output([e,f],input=('\n'.join(desc)+'\n').encode())
    v=[list(map(int,l.split())) for l in out.splitlines()];assert [r[0] for r in v]==[r[0] for r in rs]
    ck=dict(keys=len(keys),scanned=len(v),closed=sum(r[1]>0 for r in v),rows=v,columns=['orbit','charge_less_sum_of_slacks' if tree else 'maximum_charge_less_sum_of_slacks','examined_tree_pairs' if tree else 'maximum_matching_charge'])
    commit('tree4' if tree else 'pairs4',ck,t,save);print(ck,meter(t),flush=True)
if __name__=='__main__':run('--record' in sys.argv,'--tree' in sys.argv)
