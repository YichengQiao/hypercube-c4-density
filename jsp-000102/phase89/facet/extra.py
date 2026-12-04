from special import *
import runpy
column=runpy.run_path(str(HERE/'column.py'))
def setup(d):
 z=inputs(d)
 book=sorted(set(a for *_,c in z for p,W in c for u,v,x,y in W for a in (u,v)))
 assert all(q[4]in range(12,15)for q in book)
 start='\n'.join(' '.join(map(str,r))for r in [[len(book)],*book,[0]])+'\n'
 return z,book,start
def engine():
 s=column['src']().decode().replace('gap<=2;gap++','gap<=3;gap++')
 s=s.replace('int gap;', 'int gap;set<V>able;')
 s=s.replace('idx[book[j]]=j;', 'idx[book[j]]=j;V k=book[j];sort(k.begin(),k.begin()+4);able.insert(k);')
 s=s.replace('if(cost==0){color(color,both,both,one);return;}',r"""if(cost==0){
   V q{}; q[4]=16-popcount(h);
   for(int c=0;c<4;c++)q[c]=2*popcount((both>>(8*c))&255u)+popcount((one>>(8*c))&255u);
   sort(q.begin(),q.begin()+4);if(!able.count(q))return;
   color(color,both,both,one);return;}""")
 s=s.replace('assert(!banks[j].empty());','')
 return s
def test(d):
 t=local.cpu()
 s=engine().split('int main(){\n prepB();')[0]
 s=s.replace('banks[idx[spec(w)]].push_back(graph(w));','ctr[idx[spec(w)]]++;').replace('void prepB(){','map<int,long>ctr; void prepB(){')
 s+='int main(){prepB();for(int i=0;i<banks.size();i++)cout<<ctr[i]<<endl;}'
 prep.old.compile(d,s.encode())
 z,book,start=setup(d)
 def limit():resource.setrlimit(resource.RLIMIT_CPU,(45,45));resource.setrlimit(resource.RLIMIT_AS,(2*10**9,2*10**9))
 res=sp.run([d/'scan'],input=start.encode(),capture_output=True,check=True,preexec_fn=limit)
 sizes=list(map(int,res.stdout.split()))
 print(len(book),sum(sizes),max(sizes),local.cpu()-t)
 print(Counter((tuple(sorted(b)),v)for b,v in zip(book,sizes,strict=True)if gap(b)==3))
 check=dict(book=list(map(list,book)),sizes=sizes)
 f=HERE/'extra8.json';elapsed=local.cpu()-t
 if '--record'in sys.argv:f.write_text(json.dumps(dict(checked=check,cpu=elapsed))+'\n')
 else:assert json.loads(f.read_text())['checked']==check
if __name__=='__main__':
 with tempfile.TemporaryDirectory()as d:test(Path(d))
