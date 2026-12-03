"""Generate a CPU-only version of the same independent scan."""
def make(text):
    text=text.replace('#include "launch.h"','')
    txt='''struct Parallel{
        vector<Move>moves;
        Parallel(){
          V p={0,1,2,3,4,5};
          do{for(int i=0;i<64;i++)moves.emplace_back(p,i);}while(next_permutation(p.begin(),p.end()));
        }
        long run(G near,const Bank&b,const V&req,Map&best,Map&other,Keep&keep){
           set<V>ignore;
           long count=cpu(moves,near,b,ignore,best,other,keep,req,true);
           G n=base.push(near);
           for(auto& [v,grp]:keep)if(grp.size()){
               int k=32;for(G f:grp)k=min(k,matching(f,n,k-1));
               best[v]=k;
           }
           return count;
        }
    };
    '''
    return text.replace('int main(int argc',txt+'int main(int argc')
