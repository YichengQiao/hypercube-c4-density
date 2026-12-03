from pathlib import Path
import sys,json,gzip
import subprocess as sp
P=Path(__file__).resolve().parent
R=P.parents[1]/'phase82/radius'
M=R.parent/'mid'
sys.path.insert(0,str(M))
import mid
from mid import groups,generates
def build(t):
    src=(R/'inverse.cpp').read_text().replace('const int threshold=thirteen?17:19;', 'const int threshold=15;')
    src=src.replace('T.size()==19||T.size()>=21','T.size()>=15').replace('assert(thirteen || repair.size()<=25);','')
    src=src.replace('needed>=(thirteen?2:3)','needed>=1')
    src=src.replace('for(const auto& [key,board]:group) {','''map<Profile,V> total;
        if(crossing==13)for(int n=0;n<int(anchor.words.size());n++){
           auto r=anchor.words[n];for(int e:r.edges)++r.axes[e%8];total[r.axes].push_back(n);
        }
        for(const auto& [key,board]:group) {''')
    src=src.replace('for(int j=i+1;j<h;j++)for(int t=(thirteen?j:j+1);t<(thirteen?j+1:h);t++){','''V choices;
                if(needed==1)for(auto &[mass,ids]:total){
                    bool ok=true;
                    for(int q=0;q<7;q++)if(mass[otherdir(q,d)]+up[q]+letters[q]-2*(d==q)<crossing)ok=false;
                    if(ok)choices.insert(choices.end(),ids.begin(),ids.end());
                }
                for(int j=needed==1?i:i+1;j<(needed==1?i+1:h);j++)for(int t=(needed<3?j:j+1);t<(needed<3?j+1:h);t++){''')
    src=src.replace('int key=thirteen?', 'int key=needed<3?')
    src=src.replace('if(thirteen){auto it=single.find(key);','if(needed==1)pool=&choices;else if(needed==2){auto it=single.find(key);')
    src=src.replace('if(thirteen)for(int index', 'if(crossing>=11)for(int index')
    src=src.replace('auto patterns=maps(shore);', '''auto patterns=maps(shore);
        set<Profile> coefficients;
        for(const V& A:seeds.at({a,k})){
            Profile heights=label(A).axes;for(int e:A)heights[e%8]++;
            sort(heights.rbegin(),heights.rend());coefficients.insert(heights);
        }
        auto feasible=[&](Profile p){
            sort(p.begin(),p.end());
            for(auto& c:coefficients){bool ok=true;for(int i=0;i<7;i++)ok&=p[i]+c[i]>=v;if(ok)return true;}
            return false;
        };''')
    src=src.replace('auto place=[&]', '''Profile high=label(B).axes;
            for(int e:B)high[e%8]++;
            for(auto& v:high)v+=s;
            if(!feasible(high))continue;
            auto place=[&]''').replace('++valid;', '''Profile ht=high;
                for(int x:S)for(int d=0;d<7;d++){
                    if(find(S.begin(),S.end(),x^(1<<d))!=S.end())ht[d]--;
                    else if(links[x]>>d&1)ht[d]-=2;
                }
                if(!feasible(ht))return;
                ++valid;''')
    src=src.replace("auto patterns=maps(shore);", """vector<array<int,6>> patterns;
        assert(s<=6);
        for(auto &[p,g]:maps(shore)){
            array<int,6> row{};copy(p.begin(),p.end(),row.begin());patterns.push_back(row);
        }""")
    src=src.replace("for(const auto& [root,unused]:patterns)","for(const auto& root:patterns)")
    src=src.replace("for(int y:root){int x=y^u;S.push_back(x);hits+=deg[x];if(x<u && s*deg[x]>=low)first=false;}",
        """for(int a=0;a<s;a++){int x=root[a]^u;hits+=deg[x];}
           if(hits<low)continue;
           S.resize(s);
           for(int a=0;a<s;a++){int x=(S[a]=root[a]^u);if(x<u && s*deg[x]>=low)first=false;}""")
    (t/'join.cpp').write_text(src)
    sp.run(['g++','-I',str(R),'-O3','-std=c++20','-mpopcnt',t/'join.cpp','-o',t/'join'],check=True)
def prep(root,t,vs):
    valid=[r for r in groups(15) if r[0] in vs and r[2]<=32]
    need={(r[1],r[3])for r in valid}|{(r[2],r[4])for r in valid}
    for d,n in sorted(need):
        f=t/f's{d}_{n}'
        if f.exists():continue
        if (root/f.name).exists():f.symlink_to(root/f.name);continue
        print('need',d,n,flush=True)
        with f.open('wb')as out:
            sp.run([root/'seed',str(n),str(d)],check=True,stdout=out,timeout=20)
    return valid
def test(t,vs):
    valid=prep(Path('/tmp/mid82'),t,vs)
    mid.groups=lambda _:valid
    mid.trial(t,vs)
if __name__=='__main__':
    t=Path('/tmp/top83');t.mkdir(exist_ok=True)
    if not (t/'join').exists():build(t)
    test(t,list(map(int,sys.argv[1:])))
