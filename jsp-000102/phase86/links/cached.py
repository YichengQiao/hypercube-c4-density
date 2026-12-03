"""Site-parallel branching and one matching update per recursive edge."""
import lazy
from lazy import *
basic=lazy.lazysrc
def st():
 s=basic().decode().replace('array<U,8>ban)->bool{','array<U,8>ban,array<Mask,8>b,int changed)->bool{')
 s=s.replace('Mask b[8]; int slack[3]', 'int slack[3]')
 s=s.replace('b[k]=L[k].match(ban[k]);slack[owner[k]]+=b[k].cap;',
             'if(k==changed||changed<0)b[k]=L[k].match(ban[k]);slack[owner[k]]+=b[k].cap;')
 s=s.replace('self(self,next)', 'self(self,next,b,row[k])').replace('return check(check,{});','return check(check,{},{},-1);')
 a=s.index('            for(;poss;poss&=poss-1)')
 z=s.index('\n         }',a)
 s=s[:a]+'''            U bits[4],m[5]={poss,0,0,0,0};
            for(int a=0;a<n;a++){
               U yes=bits[a]=slack[owner[t[a]]]?UINT_MAX:~b[t[a]].force;
               for(int v=a+1;v;v--)m[v]=(m[v]&~yes)|(m[v-1]&yes);
               m[0]&=~yes;
            }
            if(m[0])return false;
            for(int v=1;v<rank;v++)if(m[v]){
                rank=v;point=m[v]&-m[v];int z=0;
                for(int a=0;a<n;a++)if(bits[a]&point)row[z++]=t[a];
                assert(z==v);break;
            }''' + s[z:]
 return s.encode()
def test(d,code,k):
 lazy.lazysrc=st
 save=old.save
 def emit(path,out):
    save(path.with_name(path.name.replace('lazy','cached')),out)
 old.save=emit
 lazy.run(d,code,k)
if __name__=='__main__':
 with tempfile.TemporaryDirectory()as d:test(Path(d),*(int(i)for i in sys.argv[1:3]))
