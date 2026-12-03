"""Recover all raw supersets of problematic coarse boards. Include both sheet orders."""
from control import *
from refine import find
def code():
    s=(D/'pack.cpp').read_text().split('pool[k.first].push_back(best);n++;')[0]
    s=s.replace('Raw a;','''ifstream inp(av[3]);assert(inp);
      map<W,map<int,B>>wants;map<int,set<B>>out;
      int index;
      while(inp>>index){
          W h;B p;inp>>h;for(auto&u:p)for(U&v:u)inp>>v;
          assert(inp);wants[h][index]=p;
      }
      Raw a;''')
    s=s.replace(' B b{},best;',' if(!wants.count(k.first))continue; B b{},best;')
    return s+'''
        for(auto [i,x]:wants[k.first])for(int h=0;h<2;h++){
           B b=best;if(h)swap(b[0],b[1]);
           B c=b;sub(c[0],x[0]);sub(c[1],x[1]);
           if(c==x)out[i].insert(b);
        }
    }
    assert(cin.eof()&&!cin.gcount());
    for(auto &[id,rows]:out)for(auto&b:rows){
        cout<<id;for(auto&u:b)for(U v:u)cout<<" "<<v;cout<<"\\n";
    }
    assert(cout);
}
'''
def emit(d,v):
    command=['g++','-I'+str(D),'-march=native','-std=c++20','-O3','-x','c++','-','-o',d/'recover']
    subprocess.run(command,input=code().encode(),check=True)
    by=collections.defaultdict(list)
    wanted=load()[2]
    for i,r in v.items():by[wanted.index(tuple(r[1][13:18]))].append(i)
    for k,ids in sorted(by.items()):
        key=f'v{k}';assert stamp(d/key)==ck(key)['output']
        with (d/'wanted').open('w')as f:
            for i in ids:print(i,*v[i][1][:13],file=f)
        with (d/key).open('rb')as f:
            p=subprocess.run([d/'recover','215','97',d/'wanted'],stdin=f,capture_output=True,check=True)
        for a in p.stdout.splitlines():
            i,*words=map(int,a.split());n,row,pair,_=v[i]
            assert len(words)==12 and all(u&t==u for u,t in zip(row[1:13],words))
            s=row[:1]+words+row[13:]
            claim=solve(s,pair)or find(s,pair)
            assert claim is not None,(i,n,row,s)
            r=[n,s,pair,claim];verify(r)
            yield i,r
def run(d,record):
    t=cpu();v=json.load(gzip.open(D/'tickets.json.gz'))
    done=json.load(gzip.open(D/'refine.json.gz'))
    todo={i:r for i,r in enumerate(v)if r[-1]is None and str(i)not in done}
    rs=collections.defaultdict(list)
    for i,z in emit(d,todo):rs[i].append(z)
    assert set(rs)==set(todo)
    blob=json.dumps(rs,separators=(',',':')).encode()
    name=D/'members.json.gz'
    if record:name.write_bytes(gzip.compress(blob,mtime=0))
    assert gzip.decompress(name.read_bytes())==blob
    print({k:len(g)for k,g in rs.items()},cpu()-t)
if __name__=='__main__':run(Path(sys.argv[1]),'--record'in sys.argv)

