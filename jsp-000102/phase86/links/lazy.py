"""Experimental equivalent generator. Check a complete shard against the ordinary generator."""
from path import *
def lazysrc():
 s=withpath().decode()
 def replace(a,b):
    nonlocal s
    assert s.count(a)==1,a
    s=s.replace(a,b)
 replace("struct Pl{Graph g;U force;int score;};",
         "struct Pl{Graph g;mutable U force;short score;unsigned short chamber;};")
 replace("for(auto N:small){",'''map<V,vector<pair<int,int>>> perm;
  for(auto &[v,idx]:labels)if(eps[idx]==gap){
   for(int k=0;k<768;k+=32){
     V q{};for(int b=0;b<5;b++)q[ops[k].p[b]]=v[b];
     int j=labels.at(q);
     if(cap[0][j]|cap[1][j]|cap[2][j]|cap[3][j])perm[v].push_back({k,j});
   }
  }
  for(auto N:small){''')
 a=s.index('for(int k=0;k<768;k+=32){',s.index('for(auto N:small){'))
 b=s.index('Graph images[32];',a)
 s=s[:a]+'''for(auto [k,j]:perm[spec(N)]){
        '''+s[b:]
 a=s.index('             if(!cap[i][j]||greedy')
 b=s.index('count++;',a)
 s=s[:a]+'''             if(!cap[i][j]||greedy(x,far[i],0)<32-cap[i][j])continue;
             short score=32-bound(x,far[i]);
             if(score>cap[i][j])continue;
             assert(id==-1);
             U mask=UINT_MAX;
             if(!gap){
                gr[1]=far[i];auto v=Link(0,1).match(0);assert(v.cap==32-score);mask=v.force;
             }
             bank[i][j].push_back({x,mask,score,(unsigned short)i});'''+s[b:]
 replace("auto paircap=[&]",'''auto getforce=[&](const Pl*x){
    if(x->force==UINT_MAX){
        gr[0]=x->g; gr[1]=far[x->chamber];auto p=Link(0,1).match(0);
        assert(p.cap==32-x->score);x->force=p.force;
    }
    return x->force;
};
auto paircap=[&]''')
 replace("U ban=cut&u->force&v->force;","U ban=0;if(cut){ban=cut&getforce(u);if(ban)ban&=getforce(v);}")
 replace("gr[0]=u->g;gr[1]=v->g;\n   return Link(0,1).match(ban).cap;",
         '''Graph g=u->g;
   for(int b=0;b<16;b++)g[b]&=(ban>>b&1)?0:~(ban>>16);
   return bound(g,v->g)-popcount(ban);''')
 return s.encode()
def run(d,code,k):
 t=old.cpu()
 old.IDS=tuple(select(code))
 head,rows,m=old.start(d)
 ix=[j for j in rows if (0 if max(m[j][5])==1 else 1+m[j][5].index(2))==k]
 s=lazysrc()
 src=json.load(gzip.open(HERE/('p%d-%d.json.gz'%(code,k))))
 old.compile(d,s)
 out=old.measure(d,head,rows,ix,src['checked']['limit'],60,k)
 check=out['checked']
 check['source_sha256']=src['checked']['source_sha256']
 assert check==src['checked']
 check['source_sha256']=hashlib.sha256(s).hexdigest()
 out['cumulative_cpu']=old.cpu()-t
 old.save(HERE/('lazy%d-%d.json.gz'%(code,k)),out)
if __name__=='__main__':
 with tempfile.TemporaryDirectory()as d:run(Path(d),*(int(i)for i in sys.argv[1:3]))
