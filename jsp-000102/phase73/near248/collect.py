from pathlib import Path
import sys,collections
D=Path(__file__).resolve().parent;J=D.parents[1];S=J/'phase71/column'
sys.path.insert(0,str(S))
from scan import scan_input,cpu,sha,read,gzip,json,tempfile,time,subprocess
def prepare(d):
    Q,hea,_=scan_input(248)
    quota=[hea[0]]
    for n in (131,132):
        book=read(J/f'phase64/census/atlas{n}.json.gz')['graphs']
        variants=set()
        for row in book:
            e=[w.bit_count() for w in row[:6]]
            for i,v in enumerate(e):
                if v>=24:variants.add((0xffffffff^row[i],*(e[:i]+e[i+1:])))
        quota.append(str(len(variants)))
        quota.extend(' '.join(map(str,r))for r in sorted(variants))
    for z in range(37,42):
        sub=[t for t in Q if t[0]==z]
        txt=quota+hea+[str(len(sub))]+[' '.join(map(str,r))for r in sub]
        (d/f'input{z}').write_text('\n'.join(txt)+'\n')
    src=(S/'quota.cpp').read_text().split('using M=',1)[1]
    init,rest=src.split(' int n;if(scanf("%d",&n)!=1)return 2;\n for(int ix=0;',1)
    init='namespace Q { using M='+init.replace('int main(){','int load(){')+'return 0;}'
    check='bool ok(W h,const std::array<int,6>&e){ int fail=-1;'+rest.split('int fail=-1;',1)[1].split('if(fail<0)printf',1)[0]+'return fail<0;} }'
    src=(S/'scan.cpp').read_text()
    src=src.replace('int main(int argc,char**argv){',init+'\n'+check+'\n'+(D/'group.cpp').read_text()+ '\nint main(int argc,char**argv){ if(Q::load())abort(); long raw=0,least=0,pass=0;')
    a=src.index('if(ok){printf(');b=src.index('}',a)
    src=src[:a]+'''if(!ok)continue;
                  ++raw;
                  for(int i=0;i<5;i++)if(p.d[i]==p.d[5]){
                      int s=std::popcount(H & Q::sub[i][0]);
                      if(s<k||13-s<k)ok=false;
                  }
                  if(!ok)continue;
                  ++least;
                  if(!Q::ok(H,p.d))continue;
                  ++pass;
                  emit(H,p.d);'''+src[b+1:]
    src=src[:src.rindex('}')]+'''
    fprintf(stderr,"prune %ld %ld %ld\\n",raw,least,pass);
    for(auto&[pair,x]:result){cout<<pair.first<<" "<<x;for(auto z:pair.second)cout<<" "<<z;cout<<"\\n";}
}'''
    if '--cost'in sys.argv:src=src.replace('placements++;if(counts)continue;', 'placements++;if(placements%256!=1)continue;')
    client=d/'scan.cpp';client.write_text('#include<bits/stdc++.h>\n'+ 'using namespace std;\n'+src)
    subprocess.run(['g++','-O3','-march=native','-std=c++20',client,'-o',d/'scan'],check=True)
def run():
    start=cpu();gs={}
    with tempfile.TemporaryDirectory()as td:
        d=Path(td);prepare(d)
        for i in ([int(k)for k in sys.argv[1:]if k.isnumeric()] or [37,38,39]):
            z=subprocess.run([d/'scan','248'],input=(d/f'input{i}').read_bytes(),capture_output=True,check=True,timeout=(max(1,13-cpu()+start)if '--cost'in sys.argv else 600))
            rows=[list(map(int,line.split())) for line in z.stdout.splitlines()]
            for h,n,*q in rows:
                assert h.bit_count()==13 and sum(q)==248 and min(q)==i
                gs.setdefault(h,set()).add(tuple(q))
            f=D/(('cost'if '--cost'in sys.argv else 'near')+f'{i}.json.gz');s=dict(rows=rows,diag=z.stderr.decode().splitlines())
            assert sum(r[1]for r in rows)==int(s['diag'][-1].split()[-1])
            if '--record'in sys.argv:f.write_bytes(gzip.compress(json.dumps(dict(checked=s,cpu_s=cpu()-start),separators=(',',':')).encode(),mtime=0))
            else:assert read(f)['checked']==s
            print(i,len(rows),s['diag'],len(gs),cpu()-start,flush=True)
    print('masks',len(gs),'joint',sum(map(len,gs.values())),cpu()-start)
if __name__=='__main__':run()
