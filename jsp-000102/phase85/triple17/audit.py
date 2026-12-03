from gap import *
import collections
sys.path.insert(0,str(J/'phase83'))
from audit83 import build
def run(t):
    st=cpu();inc,side,axes=build()
    raw=(t/'words').read_bytes()
    geo=json.loads((D/'geo.json').read_bytes())['checked']
    assert sha(raw)==geo[2]
    groups=collections.Counter()
    for row in raw.splitlines():
        w=set(map(int,row.split()))
        assert len(w)==len(row.split())==17 and all(e%8!=7 for e in w)
        z=0
        for e in w:z^=inc[e]
        assert z.bit_count()==57 and min((z&b).bit_count()for b in axes)==(z&axes[7]).bit_count()==3
        s={e for e in w if e<1024};u={e^1024 for e in w if e>=1024}
        assert len(s&u)==7 and len(s^u)==3
        k=int(len(u)<len(s));groups[(min(len(u),len(s)),(z&side[7][k]).bit_count())]+=1
    assert groups=={(r[0],r[1]):r[6]for r in geo[0] if r[6]}
    w=(t/'reps').read_bytes().splitlines()
    ans=[]
    for stage,n in [(0,128),(1,64)]:
        rows=ids(stage);rows=rows[::max(1,len(rows)//n)][:n]
        inp=b''.join(b'17 '+w[i]+b' 0\n'for i in rows)
        def do(exe):return sp.check_output([t/exe,*map(str,plans[stage])],env=dict(os.environ,TWEAK='0'),input=inp)
        out=do('gap')
        assert do('pack')==out
        ans.append([n,sha(out)])
    rep('audit',[[[n,k,v]for(n,k),v in sorted(groups.items())],ans],st)
if __name__=='__main__':run(Path(sys.argv[1]).resolve())
