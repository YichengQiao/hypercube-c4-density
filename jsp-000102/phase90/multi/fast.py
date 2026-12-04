from geo import *
import geo
def width(w):
    return max(min((x^y).bit_count() for x in ends(i) for y in ends(j))for i in w for j in w)
def ends(x):return x//8,x//8^(1<<(x%8))
def make(t):
    sys.path.insert(0,str(J/'phase89/pair11'))
    import limits
    bounds={}
    for n,c,v in limits.table(t):
        shape=sp.check_output([t/'upper',str(n),str(c)],stderr=sp.DEVNULL)
        w=max(width(list(map(int,s.split())))for s in shape.splitlines())
        bounds[n,c]=w
    print(bounds,flush=True)
    code=join()
    code=replace(code,'void branch(__m256i v,int i,int at,int due){',
      '''int wid=7;unsigned compatible[19],seed;
bool closeH(int a,int b){
  return pc((a/8^b/8)&~((1<<(a%8))|(1<<(b%8))))<=wid;
}
void branch(__m256i v,int i,int at,int due,unsigned mark){''')
    code=replace(code,'branch(a,i+1,next,c);','branch(a,i+1,next,c,mark);')
    code=replace(code,'++roots;branch(u,m+z,0,need);', '''++roots;
                unsigned mask=(1U<<hsize)-1;seed=0;
                if(wid<7){
                    for(int x:S)if(!t&&!bd[x]){
                        for(int j=0;j<hsize;j++)if(H[j]/8==x||endv(H[j])==x)seed|=1U<<j;
                    }
                    for(int j=0;j<hsize;j++){
                        unsigned c=0;
                        for(int k=j+1;k<hsize;k++)if(closeH(H[j],H[k]))c|=1U<<k;
                        compatible[j]=c;
                    }
                }
                branch(u,m+z,0,need,mask);''')
    code=replace(code,'for(int j=at;j<=hsize-15+i+extra;j++)go(H[j],i==14-extra?0:j+1);', '''if(wid==7){
       for(int j=at;j<=hsize-15+i+extra;j++)go(H[j],i==14-extra?0:j+1);
       }else{
       int left=15-i-extra;
       unsigned m=mark;
       for(;pc(m)>=left;m&=m-1){
          int j=countr_zero(m);mark=m&compatible[j];
          if(pc(mark)<left-1)continue;
          unsigned old=seed;
          if(old&(1U<<j))seed=0;
          if(!seed || (left>1 && (seed&mark)))go(H[j],0);
          seed=old;
       }
       }''')
    code=replace(code,'int c=due-loss[where[e]];', '''if(wid<7&&i>=15-extra)for(int j=m+z;j<i;j++)if(!closeH(e,w[j]))return;
       int c=due-loss[where[e]];''')
    code=replace(code,'Shape B(m);',''.join(f'if(n=={n}&&need=={c})wid={w};'for(n,c),w in bounds.items())+'Shape B(m);')
    geo.join=lambda:code
    geo.make(t)
if __name__=='__main__':
    t=Path(sys.argv[1]).resolve()
    if '--reuse'not in sys.argv:make(t);sys.argv.append('--reuse')
    run(t,2,int(sys.argv[2]))
