"""Two/three-site placement reconstruction and exact physical quotient checks."""
from solve import *
A=J/'phase83/arms'
def cc(t,k,s):
    (t/(k+'.cpp')).write_text(s)
    g.cc(t/(k+'.cpp'),t/k)
def make(t):
    s=(A/'reverse.cpp').read_text()
    s=s[:s.index(' vector<Edges> shores;')]+s[s.index(' while(cin>>B[0])'):]
    s=s.replace('h+need!=50','h+need!=50')
    s=s.replace('for(auto&S:shores){','''vector<Edges> shores;Edges sites;
   for(int i=0;i<128;i++)if(d[i]>=7-n&&d[i]<=2)sites.push_back(i);
   if(z==1)for(int a:sites)shores.push_back({a});
   if(z>1)for(int a:sites)for(int b:sites)if(b<a){
       if(z==2)shores.push_back({a,b});
       if(z==3)for(int c:sites)if(c<b)shores.push_back({a,b,c});
   }
   for(auto&S:shores){
      int t=0;
      for(int x:S)for(int y:S)t+=x<y&&has_single_bit((unsigned)(x^y));
      if(t+m<4+z)continue;''')
    s=s.replace('7*z-2*(z-1)+m+n-5','7*z-2*t+m+n-7')
    s=s.replace('fill(lim,lim+128,n==6?3:4);','for(int i=0;i<128;i++)lim[i]=n==5||d[i]==4?3:4;')
    s=s.replace('assert(v[7]==5);','''assert(v[7]==7);
         for(int e:w)if(all_of(faces[e].begin(),faces[e].end(),[&](int j){return tmp[j];}))return;''').replace('if(v[i]<5','if(v[i]<7')
    cc(t,'reverse',s)
    key=(J/'phase82/mid/key.cpp').read_text().split('int main()')[0]
    (t/'key.hpp').write_text(key.replace('==55','==57').replace(',55>',',57>').replace('../radius/geometry.hpp','../../phase82/radius/geometry.hpp'))
    src=(A/'audit.cpp').read_text().replace('card(w,5)','card(w,7)')
    src=src.replace('if(weight<0)return true;','''if(weight<0)return true;
    if(!s.empty()&&weight==0){
       // Explicitly switch each cut vertex. A new zero-loss edge is impossible.
       set<int> tmp(w.begin(),w.end());
       for(int x:s)for(int i=0;i<8;i++){
           int e=(x&~(1<<i))*8+i;
           if(!tmp.erase(e))tmp.insert(e);
       }
       assert(tmp.size()==15);
       for(int e:tmp){
           int x=e/8,i=e%8;bool ok=true;
           for(int j=0;j<8;j++)if(i!=j){
              int a=e^(8<<j),b=8*(x&~(1<<j))+j,c=b^(8<<i);
              if((tmp.count(a)+tmp.count(b)+tmp.count(c))%2){ok=false;break;}
           }
           if(ok)return true;
       }
    }''')
    cc(t,'verify',src)
def test(t,q):
    st=cpu();src=(t/(q+'.txt')).read_bytes()
    obj=json.loads((D/(q+'.json')).read_text())['checked']
    assert g.sha(src)==obj[1]
    with (t/'other').open('wb')as fh:
        for a in (['25','26','35','36']if q=='large'else[q]):
            z,n=map(int,a);m=15-z-n
            for k,(info,h,sg)in json.loads((D/f'geo{a}.json').read_text())['checked'].items():
                if q=='large':
                    b=int(k.split('_')[-1])
                    raw=(t/f'b{m}-{b}').read_bytes()
                    assert g.sha(raw)==h
                    raw=sp.check_output([t/'reverse',str(z),str(m),str(50-b)],input=raw)
                    assert raw.count(b'\n')==info[3],(k,raw.count(b'\n'),info)
                else:
                    raw=(t/k).read_bytes()
                    assert g.sha(raw)==sg
                fh.write(raw)
    with (t/'other').open('rb')as fh:
        ans=list(map(int,sp.check_output([t/'verify',t/(q+'.txt')],stdin=fh).split()))
    print(q,ans,flush=True)
    check(D/f'independent-{q}.json',[g.sha((t/'other').read_bytes()),ans],st)
if __name__=='__main__':
    if not __debug__:raise ValueError
    t=Path(sys.argv[1]);make(t)
    test(t,sys.argv[2])
