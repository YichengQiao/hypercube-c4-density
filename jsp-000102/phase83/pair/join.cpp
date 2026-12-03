// Appended to gauge.cpp. Axis 7 is the splitting axis.
#include <immintrin.h>
struct V {
   unsigned char x[32];
   __m256i get() const {return _mm256_loadu_si256((const __m256i*)x);}
} basev[2048],subtractv[16384],bound;
int where[1024],pool[448],m,need,w[15];
bool used[1024]={},odd[16384]={},quick;
int deg[256];
unsigned char loss[448];
long total=0,pass=0,paired=0,tied=0,zeros=0,iso=0;
int co[1024][1024];
void set_up(){
    int j=0;
    for(int i=0;i<8;i++){bound.x[i]=5;bound.x[8+i]=bound.x[16+i]=15;}
    for(int e:all_edges){
        if(endv(e)<128){pool[j]=e;where[e]=j++;}
        for(int f:squares[e])for(int i:{f/2048,f/256%8})for(int a:{0,8,16}){
            ++basev[e].x[i+a];subtractv[f].x[i+a]=2;
        }
        for(int i=0;i<8;i++)if(i!=e%8)basev[e].x[(e>>i+3&1?16:8)+i]+=2;
    }
    for(int e:pool)for(int j=0;j<18;j++)co[e][neighbors[e][j]]=squares[e][j/3];
    assert(j==448);
}
__m256i plusv(__m256i v,int e){
    v=_mm256_add_epi8(v,basev[e].get());
    for(int f:squares[e])if(odd[f])v=_mm256_sub_epi8(v,subtractv[f].get());
    return v;
}
void flip(int e,int s){
    deg[e/8]+=s;deg[endv(e)]+=s;
    for(int j=0;j<7;j++){
       int f=squares[e][j],c=(odd[f]^=1)?1:-1;
       if(j<6&&e<1024){
           loss[where[e]]+=c;
           for(int l=0;l<3;l++)loss[where[neighbors[e][3*j+l]]]+=c;
       }
    }
}
void finish(__m256i v,int k,int start,int d,int i){
    auto go=[&](int j){
        int e=pool[j],x=e>>3,y=endv(e),r=x>>k;
        if(used[e]||deg[x]==4||deg[y]==4)return;
        if((r&(r+1))||(e%8>=k&&e%8!=k+pc(r)))return;
        int next=d+6-2*loss[j];
        if(abs(next-need)>6*(14-i))return;
        w[i]=e;
        __m256i b=plusv(v,e);
        if(i<14){
            flip(e,1);
            finish(b,max(k, (int)bit_width((unsigned)y)),j+1,next,i+1);
            flip(e,-1);return;
        }
        ++total;
        if(_mm256_movemask_epi8(_mm256_cmpgt_epi8(bound.get(),b)))return;
        ++pass;
        ++deg[x];++deg[y];
        auto test=[&](){
            bool t=false;
            for(int j=0;j<m;j++)for(int u:{w[j]>>3,endv(w[j])}){
                int a=deg[u],b=deg[u-128];
                if(a+b==8)return -1;
                if(a+b==7&&(m==7?a:b)==4)t=true;
            }
            return int(t);
        };
        int status=test();
        --deg[x];--deg[y];
        if(status<0)return;
        ++paired;
        if(status==1)++tied;
        if(quick){
           bool z=false;
           for(int i=0;i<15;i++){
             int f=w[i],t=f%1024;bool neighbor=false,hit=false;
             for(int j=0;j<15;j++)if(j!=i){
                if(w[j]==(f^1024)){hit=neighbor=true;break;}
                if((w[j]^f)>=1024)continue;
                int g=co[t][w[j]%1024];if(!g)continue;
                neighbor=true;
                if(f>=1024)g+=128;
                if(!odd[g] ^ (f<1024 && (f==e||co[t][e]==g))){hit=true;break;}
             }
             if(!neighbor){++iso;z=true;break;}
             if(!hit)z=true;
           }
           if(z)++zeros;
        }else inspect(w);
    };
    if(i==14){
        int goal=(d+6-need)/2;
        for(int j=start&~31;j<448;j+=32){
            __m256i b=_mm256_loadu_si256((__m256i*)(loss+j));
            unsigned z=_mm256_movemask_epi8(_mm256_cmpeq_epi8(b,_mm256_set1_epi8(goal)));
            if(j<start)z&=~0u<<(start-j);
            for(;z;z&=z-1)go(j+countr_zero(z));
        }
    }else for(int j=start;j<448;j++)go(j);
}
int main(int argc,char**argv){
    geometry();set_up();
    m=atoi(argv[1]);need=atoi(argv[2]);quick=argc>3;
    Shape B(m);
    while(cin>>B[0]){
        for(int j=1;j<m;j++)cin>>B[j];
        int usedbits=0;auto b=_mm256_setzero_si256();
        for(int j=0;j<m;j++){
            int e=B[j];used[e]=1;usedbits|=endv(e);
            w[j]=e+1024;b=plusv(b,w[j]);flip(w[j],1);
        }
        int k=pc(usedbits);assert(usedbits==(1<<k)-1);
        for(int q=0;q<(1<<m);q++)if(pc(q)==5){
            auto v=b;int d=0,i=m;
            for(int j=0;j<m;j++)if(q>>j&1){
                int e=w[i++]=B[j];v=plusv(v,e);
                d+=6-2*loss[where[e]];flip(e,1);
            }
            finish(v,k,0,d,i);
            for(int j=m;j<i;j++)flip(w[j],-1);
        }
        for(int j=0;j<m;j++){used[B[j]]=0;flip(w[j],-1);}
    }
    cerr<<total<<" "<<pass<<" "<<paired<<" "<<tied<<" "<<zeros<<" "<<iso<<" "<<G<<" "<<signatures.size()<<"\n";
}
