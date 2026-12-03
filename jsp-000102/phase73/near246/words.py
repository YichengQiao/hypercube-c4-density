from test13 import *
sys.path.insert(0,str(J/'phase72/p246'))
import trits
def cases():
    G=groups();cases={i:(h,[v for v in q if min(v)==36])for i,(h,q)in enumerate(G)if any(min(v)==36 for v in q)}
    domain={}
    for t in ('m36','m36b'):
        z=read(t+'.json.gz')['records']
        assert sorted(r[0]for r in z)==sorted(i for i in cases if domain.get(i,'?')=='?')
        domain.update({i:s for i,s,*_ in z})
    assert '?'not in domain.values()
    return {i:t for i,t in cases.items()if domain[i]=='+'}
def main():
    start=cpu();C=cases();dest=D/'words.json.gz';save='--record'in sys.argv
    old={}if save else {w['id']:w for w in read(dest.name)}
    o=argparse.Namespace(limit=5000,per=0.5,conf=50000)
    ck=[]
    with tempfile.TemporaryDirectory()as tmp:
        p=Path(tmp);checker(p)
        for i,(h,q)in C.items():
            z=trits.single(p,i,h,q,o,old.get(i));ck.append(z)
            for w in z['words']:positive(int(w,16),h,q)
            print(i,z['complete'],Counter(int(w,16).bit_count()for w in z['words']),cpu()-start,flush=True)
    if save:dest.write_bytes(gzip.compress(json.dumps(dict(checked=ck,cpu_s=cpu()-start),separators=(',',':')).encode(),mtime=0))
    else:assert ck==read(dest.name)
if __name__=='__main__':main()
