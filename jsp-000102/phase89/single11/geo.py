"""Incremental geometry pilot for one vertical edit at minimum eleven."""
from pathlib import Path
import sys,json
D=Path(__file__).resolve().parent;J=D.parents[1]
V=J/'phase88/arms'
def replace(s,a,b):
    assert a in s,a
    return s.replace(a,b)
def join():
    s=(V/'join.cpp').read_text()
    for a,b in [('int H[14]','int H[18]'),('n==5','n==3'),
       ('k>=7-n','k>=5-n'),('n-4-3*z','n-2-3*z'),
       ('m-4-z','m-2-z'),('bound.x[i]=7','bound.x[i]=11'),
       ('hsize==7+n','hsize==11+n'),('hsize<=14 && extra<=2','hsize<=18 && extra<=4'),
       ('assert(i==13);\n      for(int j=0;j<448;j++)if(!inside[pool[j]])go(pool[j],j+1);',
        (J/'phase84/one9/extra.cpp').read_text().replace('for(int j=0;j<448;', 'int hist[448],sz=0;\nfor(int j=0;j<448;').replace('inside[e]=false;', 'hist[sz++]=e;')+'\nwhile(sz)inside[hist[--sz]]=false;')]:
        s=replace(s,a,b)
    if 'CONTROL' in sys.argv:return s
    s=replace(s,'int H[18]', 'int limits[8];int H[18]')
    s=replace(s,'Shape B(m);','''if(need==n*(n-1)/2)for(int i=0;i<=n;i++)limits[i]=i*(i-1)/2;
   if(n==5 && need==7)limits[3]=1,limits[4]=3;
   if(n==6 && need==8)limits[4]=1,limits[5]=3;
   if(n==6 && need==9)limits[3]=1,limits[4]=2,limits[5]=4;
   Shape B(m);''')
    s=replace(s,'++placed;', '''++placed;
       V lane;_mm256_storeu_si256((__m256i*)lane.x,a);
       for(int j=0;j<7;++j)if(lane.x[j]==11){
           int l=(lane.x[j+8]-11)/2,r=(lane.x[j+16]-11)/2;
           if(l+r==15 || (l+r==14 && min(l,r)<n))return;
       }''')
    s=replace(s,'bool ok=true;', '''int side[16]={};
       bool ok=true;''')
    s=replace(s,'keep=true;break;', '''keep=true;
                int j=(f/2048)^(f/256%8)^(q%8);++side[j+8*(q>>(3+j)&1)];''')
    s=replace(s,'if(!ok)return;', '''if(!ok)return;
       for(int j=0;j<8;++j)if(lane.x[j]+2*min(side[j],side[j+8])<(lane.x[j]==11?17:15))return;''')
    s=replace(s,'if(c<0||c>6*(14-i))','if(c<0||c>6*(14-i)||need-c<limits[i-m])')
    s=replace(s,'if(z==1)visit({x});', '''if(z==1){
               int mask=0;for(int e:B)mask|=endv(e);
               int tail=x>>bit_width((unsigned)mask);
               if(!(tail&(tail+1)))visit({x});
           }''')
    s=replace(s,'   auto go=[&]', '''   int rem=15-i;
   auto deficit=[&](int t){return _mm256_movemask_epi8(_mm256_cmpgt_epi8(_mm256_set1_epi8(t),v))&127;};
   unsigned axes=deficit(11-rem);
   int req=pc(axes)+pc(deficit(5-rem));
   if(req>rem || due>rem*(2*n-rem-1)/2 || 2*due<min(rem,extra))return;
   auto go=[&]''')
    return replace(s,'int x=e/8,y=endv(e);','''int x=e/8,y=endv(e);
       if(req==rem&&!(axes>>(e%8)&1))return;
       int r=w[m]/8;
       if(i==14-extra&&!bd[r]&&!deg[r]&&x!=r&&y!=r)return;''')
s=(V/'geo.py').read_text().split('def rows(')[0]
for a,b in [('dir[7]==7','dir[7]==11'),("(D/'join.cpp').read_text()","join()")]:
    s=replace(s,a,b)
exec(s)
def sample(t,n,b,nr,quick):
    m=14-n
    f=t/f'b{m}-{b}'
    if not f.exists():
        raw=sp.check_output([t/'upper',str(m),str(3*m-b//2)],stderr=sp.DEVNULL)
        f.write_bytes(raw)
    allrows=f.read_bytes().splitlines(True)
    count=len(allrows)
    nr=min(count,nr)
    data=b''.join(allrows[(2*i+1)*count//(2*nr)] for i in range(nr))
    start=cpu()
    x=sp.run([t/'go','1',str(m),str(46-b)]+(['quick'] if quick else []),
             input=data,capture_output=True,check=True)
    sec=cpu()-start
    counts=list(map(int,x.stderr.split()))
    (t/f'w{n}-{b}').write_bytes(x.stdout)
    print(n,b,count,nr,counts,round(sec,3),round(sec*count/max(1,nr)),flush=True)
    return dict(n=n,b=b,N=count,samples=nr,counts=counts,
                inputs=g.sha(data),output=g.sha(x.stdout)),sec
if __name__=='__main__':
    t=Path(sys.argv[1]).resolve();t.mkdir(parents=True,exist_ok=True)
    if sys.argv[2]=='make':make(t)
    else:sample(t,*map(int,sys.argv[2:5]),'--quick' in sys.argv)
