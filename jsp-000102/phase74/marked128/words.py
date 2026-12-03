from survey import *
import gzip,argparse
def cpp():
    src=source().replace('int dir[80];','''int dir[80],T;set<Word>child;
map<Quota,array<long,4>>counts;''').replace('102','T')
    src=src.replace('sort(a.begin(),a.end());if(!ok.count(a))return 0;','Quota ordered=a;sort(a.begin(),a.end());if(T==102&&!ok.count(a))return 0;')
    src=src.replace('wt[axis]+=sizeorbits*t;', '''
    if(t && T==103){
       for(int j=0;j<80;j++)if(w[j]){auto v=w;v[j]--;child.insert(v);}
    }
    if(t && T==102){
       auto &u=counts[ordered];int i=child.count(w);
       u[2*i]++;u[2*i+1]+=t;
    }''')
    start=src.index('     sizeorbits=visited.size()-start')
    stop=src.index(' };',start)
    return src[:start]+'''
     counts.clear();child.clear();T=103;dfs(w,Word{},mass);
     T=102;dfs(w,Word{},mass);
     for(auto&[q,s]:counts){
        cout<<h<<" "<<(visited.size()-start);
        for(int i:q)cout<<" "<<i;for(long i:s)cout<<" "<<i;cout<<endl;
     }
'''+src[stop:]
def main():
 t=cpu();qs=choices();src=cpp()
 with tempfile.TemporaryDirectory()as td:
    exe=Path(td)/'words'
    subprocess.run(['g++','-std=c++20','-march=native','-O3','-x','c++','-','-o',exe],input=src.encode(),check=True)
    dat=''.join(' '.join(map(str,r))+'\n'for r in qs).encode()
    r=subprocess.run([exe],input=dat,capture_output=True,timeout=75,check=True)
 rows=[list(map(int,v.split()))for v in r.stdout.splitlines()]
 n=sum(r[1]*(r[-1]+r[-3])for r in rows)
 ref=json.loads((D/'survey.json').read_text())['checked']
 assert n==ref['count'][-1]
 ck=dict(source=hashlib.sha256(src.encode()).hexdigest(),rows=rows,wt=[sum(v[1]*v[i]for v in rows)for i in range(7,11)])
 obj=dict(checked=ck,cpu_s=cpu()-t)
 print(len(rows),ck['wt'],cpu()-t)
 out=D/'words.json.gz'
 if '--record'in sys.argv:out.write_bytes(gzip.compress(json.dumps(obj).encode(),mtime=0))
 else:assert ck==json.loads(gzip.decompress(out.read_bytes()))['checked']
if __name__=='__main__':main()
