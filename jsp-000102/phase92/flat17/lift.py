from classes import *
def lift(t,ids,w):
    from audit83 import build
    inc,side,axes=build()
    st=cpu();rows=[];out=[]
    for i in ids:
        z=0
        for e in w[i]:z^=inc[e]
        for e,d in inc.items():
            if e in w[i] or z&d:continue
            if min(((z|d)&s).bit_count()for s in axes)!=5:continue
            rows.append((i,e));out.append(w[i]+[e])
    src=(t/'key.cpp').read_text().replace('52>','59>').replace('==52)','==59)')
    (t/'next.cpp').write_text(src)
    sp.run(['g++','-std=c++20','-march=native','-O3','-I',D,t/'next.cpp','-o',t/'next'],check=True)
    src=''.join('5 17 '+' '.join(map(str,z))+'\n'for z in out)
    a=list(map(int,sp.check_output([t/'next'],input=src,text=True).split()))
    assert len(a)==len(out) and all(j<=i and a[j]==j for i,j in enumerate(a))
    keep=sorted(set(a));print('lifts',len(out),len(keep),cpu()-st,flush=True)
    return [rows[i]for i in keep],[out[i]for i in keep]
if __name__=='__main__':
    t=Path(sys.argv[1]);ids=json.load(pr.gzip.open(t/('h'+sys.argv[2]+'.gz')))['checked'][-1]
    pr.store(t/'lift.gz',lift(t,ids,words(t)))
