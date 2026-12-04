"""Condition the four anchors on one of the exceptional high placements."""
from dualrare import *
def codes():
 s=joined().decode().replace('int a,b,c,d;','int a,b,c,d,fee;').replace('>>u.c>>u.d;','>>u.c>>u.d>>u.fee;')
 s=s.replace('Cube farWords;', 'Cube farWords,nearWords;')
 s=s.replace('h.graph=load();','for(auto &r:nearWords)cin>>r;h.graph=toGraph(nearWords);')
 s=s.replace('for(auto f:X)a.b.push_back({pack(f.g,p,b),f.score+rec.d});\n           total+=X.size();',r"""
           for(auto f:X){
             auto w=pack(f.g,p,b);
             if(fails(w,nearWords,26-rec.fee))continue;
             auto c=capgraph(toGraph(w),high[0].graph);
             if(eval(c,0,38+rec.fee,false).n<38+rec.fee)continue;
             total++;a.b.push_back({w,f.score+rec.d});
           }""")
 s=s.replace('if(d==3&&fails(a,farWords,hi))return true;', r"""
    if(d>=2){
       Cube w=a;
       for(int i=0;i<6;i++)if(popcount(w[i]|~e[i])==goal[i])w[i]|=~e[i];
       if(fails(w,farWords,hi))return true;
       if(d>=3&&fails(w,nearWords,26))return true;
    }""")
 s=s.replace('360000000','460000000')
 return s.encode()
def entries(d):
 start,E=data(d,True)
 prices=json.load(gzip.open(HERE/'dualrare8.gz'))['checked']['rows']
 cards=json.loads((HERE/'rare8.json').read_text())
 out={}
 for i,c in enumerate(cards):
    r=E[c['group']];j,l,h,n,*W=r[0]
    a=next(v for v in r[1:1+n]if v[0]==c['index'])
    rows=[[i,l,h,1,*W],a]
    pos=n+1
    for elt in prices[i]:
        z=r[pos]
        assert len(elt)==z[0]
        rows.append(z)
        pos+=1
        for fee in elt:
            rows.append([*r[pos],fee]);pos+=1
        rows.append(r[pos]);pos+=1
    assert pos==len(r)
    out[i]='\n'.join(' '.join(map(str,r))for r in rows)
 return start,out
def go(d,s,keys,file,budget=165):
 t=local.cpu();prep.old.compile(d,s)
 start,E=entries(d)
 inp=(start+'\n'.join(E[k]for k in keys)).encode()
 def limit():resource.setrlimit(resource.RLIMIT_CPU,(budget,budget)if '--record'in sys.argv else(1050,1050))
 (d/'inp').write_bytes(inp)
 with (d/'inp').open('rb')as f:
    proc=sp.Popen([d/'scan'],stdin=f,stdout=sp.PIPE,preexec_fn=limit)
    rows=[]
    for line in proc.stdout:
       print(line.decode().rstrip(),flush=True)
       rows.append(list(map(int,line.split())))
 rc=proc.wait();assert rc==0
 assert [r[0]for r in rows]==keys
 check=dict(src=hash(s),inp=hash(inp),rows=rows)
 f=HERE/file;elapsed=local.cpu()-t
 print(elapsed)
 if '--record'in sys.argv:f.write_text(json.dumps(dict(checked=check,cpu=elapsed),indent=2)+'\n')
 else:assert json.loads(f.read_text())['checked']==check
if __name__=='__main__':
 keys=list(map(int,sys.argv[1]))
 with tempfile.TemporaryDirectory()as d:go(Path(d),codes(),keys,'rare-pair'+sys.argv[1]+'.json')
