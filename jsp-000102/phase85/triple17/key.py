from geo import *
def run(t):
    st=cpu()
    src=(J/'phase82/mid/key.cpp').read_text().replace('55','57').replace('65735','65535')
    cc(t,'key',src.replace('../radius/','../../phase82/radius/'))
    raw=(t/'words').read_bytes()
    assert sha(raw)==json.loads((D/'geo.json').read_bytes())['checked'][-1]
    w=raw.splitlines(True)
    v=sp.check_output([t/'key'],input=b''.join(b'3 17 '+l for l in w))
    ids=list(map(int,v.split()))
    assert len(ids)==len(w) and all(j<=i and ids[j]==j for i,j in enumerate(ids))
    b=b''.join(w[j] for j in sorted(set(ids)))
    (t/'reps').write_bytes(b)
    print(len(set(ids)),cpu()-st)
    rep('key',[sha(v),sha(b),len(set(ids))],st)
if __name__=='__main__':run(Path(sys.argv[1]).resolve())
