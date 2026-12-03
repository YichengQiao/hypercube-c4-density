from opp87 import *
import json,collections,math,hashlib,gzip,time
R=reverse
def build(t):
    s=R.five.roots.code().split("int main(")[0]
    s+=(R.root/'phase74/both/children.cpp').read_text().split("int perm(")[0]
    s+=(P/'ind.inc').read_text()
    src=(P.parents[1]/'phase84/spectrum/reverse.cpp').read_text()
    src=src.replace("for(G A0:a){",'''long mass=0,allB=0;
  for(G A0:a){
    vector<Move> SA;int size=0;
    for(auto &m:perms){
      bool ok=true;for(int j=0;j<6;j++)if(u[j]!=u[m.p[j]]||v[j]!=v[m.p[j]])ok=false;
      if(!ok)continue;
      auto z=m.apply(A0); size+=64;
      for(auto &t:sh)if(t.apply(z)==A0)SA.emplace_back(m.p,t.point[0]);
    }
    assert(size%SA.size()==0);mass+=size/SA.size();
    long fix=b.size();
    for(int j=1;j<SA.size();j++)for(auto &g:b)fix+=SA[j].apply(g)==g;
    assert(fix%SA.size()==0);allB+=fix/SA.size();''')
    src=src.replace('cout.write((char*)&A0,24).write((char*)&B0,24);','''vector<Move> sym;
         bool keep=true;
         for(auto &s:SA){
           auto w=s.apply(B0);
           if(w<B0){keep=false;break;}
           if(w==B0)sym.push_back(s);
         }
         if(!keep)continue;
         auto J=choices(A0,B0,n,sym);
         cout<<id<<" "<<n<<" "<<SA.size()<<" "<<sym.size();
         for(auto x:A0)cout<<" "<<x;
         for(auto x:B0)cout<<" "<<x;
         for(auto x:J)cout<<" "<<x;
         cout<<"\\n";''')
    src=src.replace('cerr<<id','assert(mass==U0);cerr<<allB<<" "<<id')
    R.sp.run(['g++','-std=c++20','-O3','-march=native','-x','c++','-','-o',t/'pairs'],input=(s+src).encode(),check=True)
def main(t):
    st=R.cores.cpu()
    build(t);bank=[r[:6]for r in R.data(99)];out={}
    for k in (2,7):
        lock=json.loads((P/f'reverse{k}.json').read_bytes())['checked']
        units=[[len(bank)],*bank,*lock['arms']]
        inp=''.join(' '.join(map(str,x))+'\n' for x in units).encode()
        with (t/f'e{k}').open('wb')as f:y=R.sp.run([t/'pairs','out'],input=inp,stdout=f,stderr=R.sp.PIPE,check=True)
        stat=[list(map(int,z.split()))for z in y.stderr.splitlines()]
        assert [a[1:]for a in stat]==lock['stat']
        info=R.label(k);G=128*math.prod(math.factorial(x)for x in collections.Counter(info['q']).values())
        reduced_mass=2*sum(a*b for u,v,a,b in info['far'])
        actual=0
        for id,*v in lock['arms']:
            m=64*math.prod(math.factorial(n)for n in collections.Counter(zip(v[:6],v[6:12])).values())
            assert v[0]+v[6]==47 and info['q'].count(38)==1 and G%m==0
            actual+=G//m*v[-2]*v[-1]
        assert actual==reduced_mass
        pairs,facets,stabs=map(lambda _:collections.Counter(),range(3))
        by=collections.Counter()
        for row in (t/f'e{k}').open('rb'):
            i,n,a,b,*v=map(int,row.split());assert a%b==0
            by[i,n]+=a//b; pairs[n]+=1;facets[n]+=len(v)-12;stabs[b]+=1
        assert all(by[i,n]==z[4+n-36] for i,z in enumerate(stat)for n in range(37,65))
        z=dict(mass=actual,group=G,orbits=sum(r[0]for r in stat),pairs=pairs,facets=facets,stabs=stabs,sha=R.cores.seal(t/f'e{k}'))
        out[str(k)]=json.loads(json.dumps(z));print(k,z,flush=True)
    f=P/'far.json'
    if '--record'in sys.argv:f.write_text(json.dumps(dict(checked=out,cpu=R.cores.cpu()-st),indent=1)+'\n')
    else:assert json.loads(f.read_bytes())['checked']==out
if __name__=='__main__':
    if not __debug__:raise RuntimeError()
    main(Path(sys.argv[1]).resolve())
