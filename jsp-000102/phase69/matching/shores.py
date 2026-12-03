"""Reindex the classified near prism along its actual heavy direction."""
from project import *
def sheets(low,high,j):
    return tuple(tuple(((low[i]>>(16*s))&65535)|(((high[i]>>(16*s))&65535)<<16) for i in range(5))+(int((j>>(32*s))&0xffffffff),) for s in range(2))
def data():
    f=json.loads(gzip.decompress((D/'nears.json.gz').read_bytes()))
    return [sheets(f['roots'][i],high,j) for i,*high,j in f['rows']]
def main():
    s=cpu(); zs=data();unique=sorted(set(v for row in zs for v in row)); print('raw',len(unique)); src=(J/'phase64/census/canon.cpp').read_text().split('int main(){')[0]
    src+='''
int main(){
    Orbit cube; Graph g{};
    while(std::cin>>g[0]>>g[1]>>g[2]>>g[3]>>g[4]>>g[5]){
        auto [h,s]=cube.canonical(g);
        for(auto x:h)std::cout<<x<<" ";std::cout<<s<<"\\n";
    }
}
'''
    with tempfile.TemporaryDirectory() as td:
        p=Path(td);(p/'k.cpp').write_text(src);subprocess.run(['g++','-O3','-std=c++20','-march=native',p/'k.cpp','-o',p/'k'],check=True)
        out=subprocess.check_output([p/'k'],input=''.join(' '.join(map(str,s))+'\n' for s in unique).encode())
    css={g:tuple(map(int,row.split()))[:6] for g,row in zip(unique,out.splitlines(),strict=True)}
    pairs=Counter(tuple(sorted(css[v] for v in r)) for r in zs); ck=dict(orbits=len(set(css.values())),pairs=len(pairs),frequency=[[k,n] for k,n in sorted(Counter(pairs.values()).items())])
    if '--record' in sys.argv:(D/'shores.json').write_text(json.dumps(dict(checked=ck,cpu_seconds=round(cpu()-s,3)),indent=1)+'\n')
    else:assert ck==json.loads((D/'shores.json').read_bytes())['checked']
    print(ck,round(cpu()-s,3))
if __name__=='__main__':main()

