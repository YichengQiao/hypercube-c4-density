"""Build the two-pass matcher. The requested spectrum sum 263 selects both orders."""
from mass import *
import importlib.util
B=J/'phase73/opposite'
spec=importlib.util.spec_from_file_location('old',B/'build.py')
old=importlib.util.module_from_spec(spec);spec.loader.exec_module(old)
def make(w):
    old.make(w)
    c=(w/'common.hpp').read_text().replace('==262','==263')
    c=c.replace("V req;for(auto&i:req)cin>>i;", "for(auto&i:req)cin>>i;")
    c=c.replace('struct Data{','struct Data{ V req;')
    c=c.replace('if(!cache.count(p.req)){','assert(p.req==db.req);if(!cache.count(p.req)){')
    (w/'common.hpp').write_text(c)
    s=(w/'scan.cpp').read_text().replace('for(auto &x:out[i])for(auto &y:out[i+1])m[k].check(x,y,job.r[k].H);',
        '''long tests=m[k].tests+out[i].size()*out[i+1].size();
      auto &l=out[i];sort(l.begin(),l.end(),[](const Sheet&a,const Sheet&b){return a.cost<b.cost;});
      for(auto &y:out[i+1])for(auto &x:l){
         if(x.cost+y.cost>43)break;
         long old=m[k].failed;m[k].check(x,y,job.r[k].H);
         if(m[k].failed>old)cerr<<"ROW "<<id+k<<endl;
      }
      m[k].tests=tests;''')
    (w/'scan.cpp').write_text(s)
    f=(J/'phase73/odd58/prune.cu').read_text()
    (w/'filter.cu').write_text(f.replace('int start)','int start,int width)').replace('3375360','width'))
    with (w/'bank').open('w') as v:
        for n in [131,132]:
            for g in graph(n):
                if max(x.bit_count()for x in g[:6])>=23:print(*g[:7],file=v)
if __name__=='__main__':make(Path(sys.argv[1]))
