from twenty import sp,P,sys
def code():
    z=(P.parent/'optimal/field.cpp').read_text().replace('127','63').replace('full>=0','full>=1')
    z=z.replace('bool ok=test(l,left,split_depth);\n        return ok;',r'''
        assert(left==1);
        vector<pair<int,int>> vacant;
        for(size_t j=0;j<faces.size();j++){
           auto& f=faces[j];int u=f.lift&~mask;
           if(!u||opts[j])continue;
           assert(pc(u)==1 && pc(f.S)==1);
           int ix=countr_zero(unsigned(f.S));
           vacant.emplace_back(f.edge[ix^2],countr_zero(unsigned(u)));
        }
        assert(vacant.size()==43);
        for(int k=-1;k<int(vacant.size());k++){
            nilp=k<0?-1:vacant[k].second;
            Links s=l;bool valid=true;
            for(int i=0;i<int(vacant.size());i++){
               int e=vacant[i].first;
               if(s.pin(e/8,e%8,i==k)<0){valid=false;break;}
            }
            if(valid&&test(s,left,split_depth))return true;
        }
        return false;''')
    z=z.replace('int forced=0','int nilp=-1;int forced=0')
    marker='            for(int x=0;x<256;x++)if(plus[x]+minus[x]){'
    z=z.replace(marker,r'''
            // Tighten possible endpoint degrees by the exact blocker count.
            int delta[15]{},extra=0;
            auto pairbounds=[&](int p,int remaining,bool update){
                int x=sw[p]/8,y=x^(1<<(sw[p]%8));
                int val=block[p]+7-(nilp==p),lo=9,hi=-1,F=999;
                for(int a=row[x][0];a<=row[x][1];a++){
                  int b=val-a;
                  if(b<row[y][0]||b>row[y][1])continue;
                  int fee=lowq(a+1,a+1)+lowq(b+1,b+1)-row[x][2]-row[y][2];
                  if(fee>remaining)continue;
                  lo=min(lo,a);hi=max(hi,a);F=min(F,fee);
                }
                if(update){row[x][0]=lo;row[x][1]=hi;row[y][0]=val-hi;row[y][1]=val-lo;}
                return F;
            };
            int residual=1-max(opp,(int)(nilp>=0))-qU;
            for(int i=6;i<15;i++)extra+=(delta[i]=pairbounds(i,residual,false));
            if(extra>residual)return false;
            for(int i=6;i<15;i++)pairbounds(i,residual-extra+delta[i],true);
            if(residual==extra)for(int x=0;x<256;x++)if(!plus[x]&&!row[x][2]){
                row[x][0]=max(5,row[x][0]);row[x][1]=min(6,row[x][1]);
                if(row[x][0]>row[x][1])return false;
            }
''' + marker)
    return z
def build(out):
    sp.run(['g++','-std=c++20','-O3','-march=native','-x','c++','-','-o',out],input=code().encode(),check=True)
if __name__=='__main__':build(sys.argv[1])
