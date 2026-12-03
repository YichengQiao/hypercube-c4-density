from pilot import *
def seedgen(t):
    src=(R/'seed.cpp').read_text().replace("t<=12","t<=15")
    src=src.replace("Shape ext=s;", """int loss=value-current;
                if((n+1)*loss>2*value)continue;
                for(int f:squares[e])hist[f]++;
                bool smaller=false;
                for(int u:s){
                    int b=0;for(int f:squares[u])b+=!(hist[f]&1);
                    if(b<loss){smaller=true;break;}
                }
                for(int f:squares[e])hist[f]--;
                if(smaller)continue;
                Shape ext=s;""")
    (t/'rare.cpp').write_text(src)
    sp.run(['g++','-O3','-mpopcnt','-std=c++20','-I',R,t/'rare.cpp','-o',t/'rare'],check=True)
def gen(t,ks):
    for k in ks:
        f=t/f's34_{k}'
        with f.open('wb')as out:sp.run([t/'rare',str(k),'34'],stdout=out,check=True)
        print(k,f.stat().st_size,flush=True)
if __name__=='__main__':
    t=Path('/tmp/el83')
    seedgen(t)
    gen(t,list(map(int,sys.argv[1:])))
