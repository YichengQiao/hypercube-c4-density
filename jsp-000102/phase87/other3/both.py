from joint import *
def probe2(t):
    st=cpu();src=(HERE/'joint.cpp').read_text()
    obj=gzip.decompress((J/'phase74/near129/atlas.gz').read_bytes())
    (t/'six129').write_bytes(b''.join(obj[i:i+24]for i in range(0,len(obj),32)))
    src=src.replace('cerr<<"pairs oriented high at zero','''pairs.clear();hit.clear();
    ifstream fi(av[3]);
    long n0=0;
    int i,j;
    while(fi>>i>>j){
      A a=W[i],b=W[j];
      int t=mass(a[1])+mass(a[3])+b[1][0]+b[3][0];
      if(t==129&&a[1][4]+a[3][4]==26){
         auto s=key(a[1],a[3],b[1],b[3]);
         hit[s]=0;n0++;
      }
      pairs.push_back({i,j});
    }
    cerr<<"considered "<<n0<<" ";
    cerr<<"pairs oriented high at zero''')
    src=src.replace('if(!matching.count(key(a[0],a[2],b[0],b[2])))continue;',
    '''auto v=key(a[1],a[3],b[1],b[3]);if(hit.count(v)&&!matching.count(v))continue;''')
    (t/'both.cpp').write_text(src)
    sp.run(['g++','-std=c++20','-O3','-march=native',t/'both.cpp','-o',t/'both'],check=True)
    for n in (3,1):
        out=sp.run([t/'both',t/'six129',t/f'both{n}',t/f'pairs{n}'],input=(t/f'room{n}').read_bytes(),capture_output=True)
        print(out.stderr.decode(),flush=True)
        out.check_returncode()
        print(hashlib.sha256((t/f'both{n}').read_bytes()).hexdigest(),cpu()-st)
if __name__=='__main__':probe2(Path('/tmp/x87'))
