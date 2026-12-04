from core import *
def hard():
 s=engine().decode()
 r=(HERE/'exact.cpp').read_text().split('V counts(')[0].split('using W=')[1]
 r='namespace extra{using W='+r+'}\n'
 s=s.replace('namespace anchors {',r+'namespace anchors {')
 s=s.replace('blocks[j]|=1u<<t;', 'extra::masks[j]=blocks[j]|=1u<<t;')
 needle='fails(a,farWords,hi-fee)'
 assert s.count(needle)==1
 s=s.replace(needle,r"""fails(a,farWords,hi-fee)
         ||([&](){
             if(d!=2)return false;
             extra::V v;
             for(int i=0;i<6;i++)v[i]=image(a[i]&farWords[i],i);
             extra::best=hi-fee+1;
             return extra::value(v)>=extra::best;
           }())""")
 s=s.replace('for(auto &u:a.b)if(!search(1,b,u.g,domain[a.key],max(lo,u.lo)))return false;',r"""
       int index=0;long next=0;
       for(auto &u:a.b){
          index++;
          if(test>=next){cerr<<"progress "<<b<<" "<<index<<" "<<a.b.size()<<" "<<test<<endl;next=test+250000000;}
          if(!search(1,b,u.g,domain[a.key],max(lo,u.lo)))return false;
       }""")
 return s.encode().replace(b'460000000',b'1300000000')
if __name__=='__main__':
 keys=list(map(int,sys.argv[1]))
 with tempfile.TemporaryDirectory()as d:go(Path(d),hard(),keys,'rare-heavy'+sys.argv[1]+'.json')
