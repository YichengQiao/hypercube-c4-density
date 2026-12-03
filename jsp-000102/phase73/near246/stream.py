from words import *
sys.path.insert(0,str(J/'phase72/colors'))
import fill
def stream():
    t=cpu();base=cases();src=read('words.json.gz')
    assert sorted(z['id']for z in src)==sorted(base)
    assert all(z['complete']for z in src)
    pairs=[];bins=Counter();charts=set()
    for b in src:
        i=b['id'];h,q=base[i]
        for w in b['words']:
            w=int(w,16);assert w.bit_count()==246;positive(w,h,q)
            v=tuple((w&c).bit_count()for c in cols)
            pairs.append((h,w));bins[tuple(sorted(v))]+=1
            charts.add((i,v))
    print(len(pairs),len(charts),bins,flush=True)
    with tempfile.TemporaryDirectory() as p:
        exe=Path(p)/'color'
        # Do not require ordinary maximality for this count.
        source=fill.src().replace('if(!possible(x,y))return;','')
        subprocess.run(['g++','-std=c++20','-O3','-march=native','-x','c++','-','-o',exe],input=source.encode(),check=True)
        data=''.join(str(i)+' '+str(h)+' '+''.join(str(w>>(2*j)&3)for j in range(192))+'\n'for i,(h,w)in enumerate(pairs)).encode()
        cmd=[exe]+([sys.argv[sys.argv.index('--export')+1]]if '--export'in sys.argv else [])
        res=subprocess.check_output(cmd,input=data,timeout=12)
    rows=[list(map(int,z.split()))for z in res.splitlines()]
    assert [s[0]for s in rows]==list(range(len(pairs)))
    ck=dict(count=sum(r[3]for r in rows),max_count=max(r[3]for r in rows),per_word=[r[3]for r in rows],charts=len(charts),specs=[[list(x),n]for x,n in sorted(bins.items())])
    print(ck['count'],ck['max_count'],cpu()-t)
    if '--record'in sys.argv:(D/'stream.json.gz').write_bytes(gzip.compress(json.dumps(dict(checked=ck,cpu_s=cpu()-t)).encode(),mtime=0))
    else:assert ck==read('stream.json.gz')
if __name__=='__main__':stream()
