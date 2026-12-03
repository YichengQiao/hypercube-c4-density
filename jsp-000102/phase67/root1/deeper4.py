from common import *
def run(save):
    st=cost();info=json.loads((HERE/'force4.json').read_bytes())['checked'];marked={int(k):v for k,v in info['forced'].items()}
    verify=[r for r in front() if r[0] in marked]
    src=(PREV/'affine/fast.cpp').read_text().replace('"../../phase64/censuscheck/conditional.cpp"','"'+str(HERE.parents[1]/'phase64/censuscheck/conditional.cpp')+'"')
    old='bool closed=refute(s,array<unsigned char,20>{},0,0);';assert src.count(old)==1
    src=src.replace(old,'array<unsigned char,20> ex{}; for(auto&b:ex){unsigned t;cin>>t;assert(t<=255);b=t;} bool closed=refute(s,ex,0,0);')
    with tempfile.TemporaryDirectory() as tmp:
        td=Path(tmp);e=td/'propagate';cc=td/'p.cpp';cc.write_text(src)
        sp.run(['g++','-O3','-std=c++20','-march=native','-Wno-return-type','-include','cinttypes',cc,'-o',e],check=True)
        words=fast.chart(1)+''.join(' '.join(map(str,(j,h,n,g,*marked[j])))+'\n' for j,h,n,g in verify)
        proc=sp.run([e,'12','10','9500','3'],input=words.encode(),capture_output=True,check=True)
        tail=[int(l.split()[0]) for l in proc.stdout.splitlines()]
    gone=sorted(set(marked)-set(tail))
    data=dict(try_rows=sorted(marked),closed=gone,remaining=tail,closed_labels=sum(n for j,h,n,g in verify if j in gone),nodes=list(map(int,proc.stderr.split()))[:3])
    commit('deeper4',data,st,save);print(data,meter(st),flush=True)
if __name__=='__main__':run('--record' in sys.argv)
