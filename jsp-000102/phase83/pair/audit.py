from alone import *
def control():
    toggled={1,2,4,129,130,132}
    def H(x,i):return ((x>>(i+1)).bit_count() ^ (x in toggled) ^ ((x^(1<<i))in toggled))&1
    def G(x,i):return H(x,i) ^ (i==7 and x in (0,128))
    d=lambda a,b:sum(a(b,i)for i in range(8))
    assert (d(H,0),d(H,128),d(G,0),d(G,128))==(3,4,4,5)
    for i in range(8):
        for j in range(i):
            for x in range(256):
                if x&((1<<i)|(1<<j)):continue
                def q(a):return a(x,i)+a(x,j)+a(x^(1<<i),j)+a(x^(1<<j),i)
                assert q(H)%2 and q(G)<4
    return [sum(d(a,x)for x in range(256))//2 for a in (H,G)]
def run(t):
    g.cc(D/'physical.cpp',t/'physical')
    out={'control_edges':control()}
    for i,b in enumerate(['one','many','zero']):
        q=json.loads((D/(b+'.json')).read_bytes())['checked']
        if i<2:
            s=(t/f'all{i}').read_bytes()
            sig=json.loads((D/'positive.json').read_bytes())['checked']['all'+str(i)]
            expected=[sig[0],sum(q[0][:2])]
        else:
            s=(t/'zero.txt').read_bytes();sig=q
            expected=[q[0][-1],0]
        assert g.sha(s)==sig[1]
        v=sp.check_output([t/'physical',str(i)],input=s)
        assert list(map(int,v.split()))==expected
        out[b]=expected
    return out
if __name__=='__main__':
    if not __debug__:raise ValueError
    st=cpu()
    receipt(D/'audit.json',dict(checked=run(Path(sys.argv[1]).resolve()),cpu=cpu()-st))
