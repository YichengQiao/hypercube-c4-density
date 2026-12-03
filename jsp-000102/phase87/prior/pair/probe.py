"""7+8 horizontal placements after assuming the two smaller splits closed."""
import sys
from pathlib import Path
ROOT=Path(__file__).resolve().parent
sys.path.insert(0,str(ROOT.parent))
from rapid import *
def prep(t):
    src=J/'phase83/pair'
    s=(t/'g.cpp').read_text().split('// inspect(w) sees')[0]
    s=s.replace('  int sub[4]',"""  for(int e:w)if(hit[e]==7)return;
  int primary=0;
  for(int e:w)primary+=e>=1024;
  primary=(primary==7?side[7]:52-side[7]);
  for(int k=0;k<7;k++)if(dir[k]==5){
    int count[2]={},cross=0;
    for(int e:w)if(e%8!=k)count[e/8>>k&1]++;else ++cross;
    if(min(count[0],count[1])==5)return;
    if(cross==0){
       if(min(count[0],count[1])<=6)return;
       if((count[1]==7?side[k]:52-side[k])<primary)return;
    }
  }
  int sub[4]""")
    s=s.replace('       if(h<3','''       if(delta==0)for(int i=0;i<=h;i++)
           if(bad[sub[i]]&~mask[i])return false;
       if(h<3''')
    s+=(src/'tied.cpp').read_text().split('int main()')[0]
    s+=(src/'join.cpp').read_text().replace('if(status==1)++tied;','if(status==1){++tied;return;}')
    s=s.replace('}else inspect(w);','}else if(!transferred(w))inspect(w);')
    s=s.replace('int goal=(d+6-need)/2;', 'int goal=(d+6-need)/2;if(goal<=0)return;')
    s=s.replace('auto v=b;int d=0,i=m;',"""bool bad=false;
            for(int j=0;j<m;j++)if(!(q>>j&1)){
                bool killed=true;
                for(int f:squares[w[j]])if(!odd[f])killed=false;
                if(killed){bad=true;break;}
            }
            if(bad)continue;
            auto v=b;int d=0,i=m;""")
    (t/'pair.cpp').write_text(s)
    sp.run(['g++','-std=c++20','-O3','-march=native','-I',P,t/'pair.cpp','-o',t/'pair'],check=True)
def seed(t,a):
    m,b=(7,a)if a<=22 else (8,52-a)
    return m,52-b,sp.check_output([t/'u',str(m),str(3*m-b//2)],stderr=sp.DEVNULL)
def probe(t):
    prep(t)
    for a in (30,28,26,24,22,20,18):
        st=geo.cpu();m,k,b=seed(t,a)
        rows=b.splitlines(True);part=rows[::max(1,len(rows)//(1 if a<=22 else 8))]
        r=sp.run([t/'pair',str(m),str(k)],input=b''.join(part),capture_output=True,check=True)
        print(a,len(rows),len(part),r.stderr.decode().strip(),geo.cpu()-st,flush=True)
if __name__=='__main__':probe(Path(sys.argv[1]))
