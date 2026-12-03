"""Shortest words of size 14 and exact cancellation 24."""
from pathlib import Path
import sys,subprocess as sp,json,resource
D=Path(__file__).resolve().parent
sys.path.insert(0,str(D.parents[1]/'phase83/pair'))
import alone as a
cpu,sha,rep,edit=a.cpu,a.g.sha,a.receipt,a.replace
B=a.B/'broad'
def cc(t,k,s):
    (t/(k+'.cpp')).write_text(s)
    sp.run(['g++','-std=c++20','-march=native','-O3','-I',D,'-I',B,t/(k+'.cpp'),'-o',t/k],check=True)
def bank(t):
    st=cpu()
    f=(B/'peel.cpp').read_text()
    s=(B/'main.cpp').read_text().split('int main(')[0]
    f=edit(f,'int main(', 'int N;int pc(int x){return popcount(unsigned(x));}\n'+s+'int main(')
    f=edit(f,'Shapes next;', 'N=i;Shapes next;')
    f=edit(f,'for(int z:all_edges){','''unsigned char touch[2048]={};
   for(int e:s)for(int z:neighbors[e])touch[z]++;
   for(int z:all_edges){
    if(c+touch[z]<minc[i])continue;''')
    f=edit(f,'if(c+a<minc[i]','if(c+a>target||c+a<minc[i]')
    f=edit(f,'for(int e:s){\n     int b=7;','''++deg[x];++deg[y];
    auto score=[&](int e){int t=deg[e/8],u=deg[endv(e)];return 8*min(t,u)+max(t,u);};
    for(int e:s){
     int b=7;''')
    f=edit(f,'if(b<a)', 'if(b<a ||(b==a&&score(e)<score(z)))')
    f=edit(f,'Shape t=s;t.push_back(z);','''Shape t=s;t.push_back(z);
    if(i>=6){array<int,15> w{};copy(t.begin(),t.end(),w.begin());if(shortcut(w))continue;}''')
    f=edit(f,'if(skip)continue;\n    Shape','--deg[x];--deg[y];if(skip)continue;\n    Shape')
    f=edit(f,'Shapes layer','''minc[11]=16;
 for(int i=11;i>=2;i--)minc[i-1]=minc[i]-2*minc[i]/i;
 Shapes layer''')
    f=edit(f,'b==a&&score','b==a&&!(i>=13&&a==3)&&score')
    f=edit(f,'++deg[x];++deg[y];','''++deg[x];++deg[y];
    if(i==12 && c+a==18)for(auto d:deg)if(d>=3){skip=1;break;}''')
    cc(t,'peel',f)
    with open(t/'w14','wb')as out:
        p=sp.Popen([t/'peel','14','24'],stdout=out,stderr=sp.PIPE)
        data=[]
        for l in p.stderr:
            print(l.decode().strip(),flush=True)
            data.append(list(map(int,l.split())))
        assert p.wait()==0
    raw=(t/'w14').read_bytes()
    assert raw.count(b'\n')==data[-1][-1]
    rep(D/'bank.json',dict(checked=[data,sha(raw),len(raw)],cpu=cpu()-st,rss=resource.getrusage(-1).ru_maxrss))
if __name__=='__main__':
    if not __debug__:raise ValueError
    t=Path(sys.argv[1]).resolve();t.mkdir(exist_ok=True,parents=True);bank(t)
