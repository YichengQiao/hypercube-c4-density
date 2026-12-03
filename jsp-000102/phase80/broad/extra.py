from big import *
def run(p):
 c=(root/'phase79/lights/local.cpp').read_text().split('int main(')[0]
 c=c.replace('struct Case{','struct Case{int X,Y,axis,dx;').replace('const int u=lowq', '''if(x==X){hi=min(hi,dx);lo=max(lo,dx);}
                if(x==Y)hi=min(hi,7-dx);
                if(lo>hi)return false;
                const int u=lowq''')
 c=c.replace('row[x]={lo,hi,u,g,h}', 'row[x]={yes,8-no,u,g,h}').replace('for(int d=lo;d<=hi;d++){','''for(int d=lo;d<=hi;d++){
                if((x==X&&d!=dx)||(x==Y&&d>7-dx))continue;''')
 c=c.replace('if(!changed){','''
            int danger=0;
            for(int a=0;a<8;a++)if(a!=axis&&l.value(X,a)!=1)
             for(int b=0;b<a;b++)if(b!=axis&&l.value(X,b)!=1){
               int A=X^(1<<a),B=X^(1<<b);
               int i=st[8*(A&~(1<<b))+b],j=st[8*(B&~(1<<a))+a];
               if(i==-1&&j>=0&&!(mask>>j&1)&&l.value(A,b)!=0)danger|=1<<j;
               if(j==-1&&i>=0&&!(mask>>i&1)&&l.value(B,a)!=0)danger|=1<<i;
             }
            if(pc(danger)<=7-2*dx)return false;
            if(!changed){''')
 c+=(here/'extra.cpp').read_text()
 (p/'e.cpp').write_text(c)
 subprocess.run(['g++','-O3','-march=native','-std=c++20',str(p/'e.cpp'),'-o',str(p/'e')],check=True)
 v=(p/'14').read_text().splitlines()
 with (p/'erows').open('w')as f:
  for s in (p/'one.res').read_text().splitlines():print(s,v[int(s.split()[0])-1],file=f)
