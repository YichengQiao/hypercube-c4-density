"""Bounded spin pricing. Every unpriced row is retained."""
from geo import *
import inspect,os
def make(t):
    m=J/'phase82/mid';r=m.parent/'radius'
    env=dict(P=m,R=r)
    source=(m/'price.py').read_text().split('def build(t):')[1].split('    sp.run')[0]
    exec('def make(t):'+source,env);env['make'](t)
    s=(t/'price.cpp').read_text()
    s=edit(s,'?-56:','?-58:');s=edit(s,'pool.size()==55','pool.size()==57')
    s=edit(s,'  auto bit=', '  int changed[2048]={};for(auto e:sw)changed[e]=1;auto bit=')
    s=edit(s,'int(sw.contains(edge(x,i)))','changed[edge(x,i)]')
    s=edit(s,'  reverse(B.begin()','  if(answer<1){cout<<answer<<" "<<width<<" 0 0 0 0 0 1\\n";continue;}\n  reverse(B.begin()')
    cc(t,'gap',s)
plans=[(160000,18,0),(330000,20,0),(420000,19,1)]
cuts=[0,2048,18432,34816,51200,65695]
def ids(stage):
    if not stage:return list(range(cuts[-1]))
    return [i for j in range(len(cuts)-1 if stage==1 else 1)
            for i in json.loads((D/f'gap{stage-1}-{j}.json').read_bytes())['checked'][-1]]
def run(t,stage,k):
    st=cpu();raw=(t/'reps').read_bytes()
    assert sha(raw)==json.loads((D/'key.json').read_bytes())['checked'][1]
    assert 'CUBE48_EMIT_PLAN' not in os.environ
    w=raw.splitlines();rows=ids(stage)
    if not stage:rows=rows[cuts[k]:cuts[k+1]]
    cap,width,style=plans[stage];tail=[];n=nodes=0;hashes=[]
    for a in range(0,len(rows),1024):
        cur=rows[a:a+1024]
        data=b''.join(b'17 '+w[i]+b' 0\n' for i in cur)
        worker="pack" if stage or k>=3 else "gap"
        y=sp.check_output([t/worker,*map(str,plans[stage])],input=data,env=dict(os.environ,TWEAK="0"))
        hashes.append(sha(y))
        for i,r in zip(cur,y.splitlines(),strict=True):
            n+=1
            if r==b'x':tail.append(i);continue
            f=list(map(int,r.split()));assert len(f)==8 and f[1]<=width and 0<=f[4]<=cap
            nodes+=f[4]
            if f[-2:]!=[0,1] or f[4]>=cap:tail.append(i)
        print(stage,k,n,len(tail),cpu()-st,flush=True)
    rep(f'gap{stage}-{k}',[n,nodes,hashes,tail],st)
if __name__=='__main__':
    t=Path(sys.argv[1]).resolve()
    if sys.argv[2]=='make':make(t)
    else:run(t,*map(int,sys.argv[2:4]))
