"""Second full geometric cut sweep, based on the physical slice iterator from phase68."""
import gzip,itertools,json,collections,hashlib,subprocess,tempfile,time,argparse
from pathlib import Path
from physical import cpu,P,J
def once(s,old,new):
    assert s.count(old)==1,old
    return s.replace(old,new)
def main():
    ap=argparse.ArgumentParser();ap.add_argument('--record',action='store_true');a=ap.parse_args();c=cpu();t=time.monotonic()
    src=(J/'phase68/next12/cuts_independent.cpp').read_text()
    src=once(src,'if(a>=4*bounds[k])','if(a>=4*(bounds[k]-1))')
    start=src.index('    for(int a=41;');end=src.index('    for(int k=4;k<=6;',start)
    src=src[:start]+'''    std::array<int,6> parts{};
    for(int d=40;d<=41;d++) for(int a=d;a<=44;++a)for(int b=d;b<=44;++b)for(int c=d;c<=44;++c)
        for(int e=d;e<=44;++e)for(int f=d;f<=44;++f)if(a+b+c+e+f+d==248)profiles.push_back({a,b,c,e,f,d});
    static std::vector<std::array<int,64>> needs;
    for(auto p:profiles){std::array<int,64> a{};for(int m=0;m<64;m++)for(int j=0;j<6;j++)if(m>>j&1)a[m]+=p[j];needs.push_back(a);}
    auto bound=[&](M w,int k){int c=0;for(U s:coordinates)c+=cost[4][_pext_u32(w,s)];return std::min(c/4,bounds[k]);};
'''+src[end:]
    src=once(src,'        for(M lo:part)for(M hi:halves[12-k]){','''        std::map<M,int> caps;for(M u:part)caps[u]=bound(u,k);for(M u:halves[12-k])caps[u]=bound(u,12-k);
        for(M lo:part)for(M hi:halves[12-k]){''')
    src=once(src,'#include <set>','#include <set>\n#include <map>')
    start=src.index('            // A bit');end=src.index('        }\n        std::fprintf',start)
    src=src[:start]+'''            int mx=caps[lo]+caps[hi];if(mx<207)continue;
            std::array<int,64> cap{};bool fail=false;int q=0;
            for(auto& sl:families){
                int n=std::popcount(unsigned(sl.axes));int result=0;
                for(U w:sl.words)result+=cost[n][_pext_u64(H,w)];
                cap[sl.axes]=result;if(result<40*n){fail=true;break;}
                if(n==4)q+=result;
            }
            if(fail||q<2480)continue;
            for(int b=0;b<(int)profiles.size();b++){
                if(mx+profiles[b][5]<248)continue;
                bool good=true;for(auto &sl:families)if(cap[sl.axes]<needs[b][sl.axes]){good=false;break;}
                if(good){std::printf("%llu",(unsigned long long)H);for(int x:profiles[b])std::printf(" %d",x);std::printf("\\n");}
            }
'''+src[end:]
    # Store the compiled source digest as it carries the exact specialization.
    caps=(J/'phase63/transfer/caps.txt').read_bytes()
    with tempfile.TemporaryDirectory() as tdir:
        d=Path(tdir);(d/'c.cpp').write_text(src);exe=d/'c';subprocess.run(['g++','-O3','-mbmi2','-std=c++20',d/'c.cpp','-o',exe],check=True)
        proc=subprocess.run([exe],input=caps,capture_output=True,check=True)
    calc=sorted(tuple(map(int,l.split())) for l in proc.stdout.splitlines())
    raw=json.loads(gzip.decompress((P/'sections.json.gz').read_bytes()))['checked']['rows']
    expect=sorted((int(H),*d) for i,H,*d in raw)
    assert calc==expect;checked=dict(rows=len(calc),rows_sha=hashlib.sha256(str(calc).encode()).hexdigest(),src_sha=hashlib.sha256(src.encode()).hexdigest())
    f=P/'cut-audit.json';usage=dict(cpu=round(cpu()-c,3),wall=round(time.monotonic()-t,3))
    if a.record:f.write_text(json.dumps(dict(checked=checked,usage=usage),indent=1)+'\n')
    else:assert json.loads(f.read_bytes())['checked']==checked
    print(checked,usage)
if __name__=='__main__':main()

