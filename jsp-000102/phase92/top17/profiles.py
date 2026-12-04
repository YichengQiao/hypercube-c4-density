from top import *
def rate(data):
    a=[0,0,0]
    for row in data.splitlines():
        h=0
        for x in map(int,row.split()[1:]):h^=1<<(x%8)
        p=h.bit_count()
        assert p in (1,3,5)
        a[p//2]+=1
    return a
def sample(t,record):
    st=cpu();out=[]
    for n,a,M,k,_,_,z,h in json.loads((P.parent/'flat17'/'positive.json').read_bytes())['checked']:
        data=(t/f's{n}-{a}').read_bytes()
        assert sha(data)==h
        out.append([17,n,a,M,k,rate(data)])
    s=(t/'pos.cpp').read_text().replace('17','15')
    for a,b in [('j==6','j==5'),('m+6','m+5'),('j>=6','j>=5'),('j<6','j<5'),('m-6+j','m-5+j'),('j==5?','j==4?'),('final<=7','final<=6')]:
        assert a in s;s=s.replace(a,b)
    (t/'s15.cpp').write_text(s)
    sp.run(['g++','-march=native','-O3','-std=c++20','-I',P,t/'s15.cpp','-o',t/'g15'],check=True)
    for n,K in [(5,120),(6,36),(7,5)]:
        for a in [24,26,28]:
            m=15-n
            raw=sp.check_output([t/'u',str(m),str(3*m-(54-a)//2)],stderr=sp.DEVNULL).splitlines(True)
            k=min(K,len(raw));data=b''.join(raw[(2*i+1)*len(raw)//(2*k)]for i in range(k))
            r=sp.run([t/'g15',str(n),str(a),'0'],input=data,capture_output=True,check=True)
            out.append([15,n,a,len(raw),k,rate(r.stdout)])
            print(out[-1],flush=True)
    for i in (15,17):
        print(i,[sum(x[-1][j]for x in out if x[0]==i)for j in range(3)])
    f=P/'profiles.json'
    if record:f.write_text(json.dumps(dict(checked=out,cpu=cpu()-st),indent=1)+'\n')
    else:assert json.loads(f.read_bytes())['checked']==out
if __name__=='__main__':sample(Path(sys.argv[1]),'--record'in sys.argv)
