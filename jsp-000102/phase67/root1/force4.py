from common import *
from cuts4 import input_tables
def run(save):
    st=cost();rs=[r for r in front() if r[-1]==4]; keys=set();jobs=[]
    for j,h,n,g in rs:
        parts=[]
        for l,(tri,cc) in enumerate(zip(L.triples,L.chart(roots[1]))):
            local=[(w,L.bit8(h,loc),mp[24:]) for w,p,loc,mp in cc]
            gap=sum(caps[w][m] for w,m,mp in local)-85-sum(43 if i<3 else 39 for i in tri)
            if gap<=9:parts.append((l,gap,local));keys.update((w,m) for w,m,mp in local)
        jobs.append((j,parts))
    order=sorted(keys);idx={key:j for j,key in enumerate(order)};tables=input_tables(keys);words=[str(len(keys)),str(len(rs))]
    for j,parts in jobs:
        words.append(f'{j} {len(parts)}')
        for l,s,terms in parts:
            words.append(str(s))
            for w,m,mp in terms:words.append(' '.join(map(str,(idx[w,m],caps[w][m],*mp))))
    with tempfile.TemporaryDirectory() as tmp:
        td=Path(tmp);f=td/'scores';e=td/'pair';f.write_bytes(b''.join(tables[k] for k in order))
        sp.run(['g++','-O3','-std=c++20','-Wno-unused-result','-Wno-return-type','-march=native',HERE/'force.cpp','-o',e],check=True)
        out=sp.check_output([e,f],input=('\n'.join(words)+'\n').encode())
        lookup={};strong={}
        for (j,parts),line in zip(jobs,out.splitlines(),strict=True):
            a=list(map(int,line.split()));assert a[0]==j and len(a)==1+8*len(parts)
            masks=[0]*20;reduced=[]
            for z,(l,s,terms) in enumerate(parts):
                fs=a[1+8*z:9+8*z];masks[l]=sum(1<<v for v,f in enumerate(fs) if f==0)
                reduced.extend((l,v,x) for v,x in enumerate(fs) if x<s)
            if reduced:strong[j]=reduced
            if any(masks):lookup[j]=masks
        src=(PREV/'affine/fast.cpp').read_text().replace('"../../phase64/censuscheck/conditional.cpp"','"'+str(HERE.parents[1]/'phase64/censuscheck/conditional.cpp')+'"')
        old='bool closed=refute(s,array<unsigned char,20>{},0,0);';assert src.count(old)==1
        src=src.replace(old,'array<unsigned char,20> ex{}; for(auto&b:ex){unsigned t;cin>>t;assert(t<=255);b=t;} bool closed=refute(s,ex,0,0);')
        cc=td/'search.cpp';cc.write_text(src);sp.run(['g++','-O3','-std=c++20','-march=native','-Wno-return-type','-include','cinttypes',cc,'-o',e],check=True)
        ins=fast.chart(1)+''.join(' '.join(map(str,(j,h,n,g,*lookup[j])))+'\n' for j,h,n,g in rs if j in lookup)
        r=sp.run([e,'4','9','500','2'],input=ins.encode(),capture_output=True,check=True)
        rem=[int(l.split()[0]) for l in r.stdout.splitlines()]
    data=dict(initial=18,resource_bounds=strong,forced=lookup,marked=len(lookup),locally_open=rem,closed=sorted(set(lookup)-set(rem)),nodes=list(map(int,r.stderr.split()))[:3])
    commit('force4',data,st,save);print('strong',len(strong),'with forced cells',len(lookup),'closed',data['closed'],data['nodes'],meter(st))
if __name__=='__main__':run('--record' in sys.argv)
