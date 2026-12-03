from pilot import *
c=[12000,19,1,4]
def run(d,exe,k0,k1,record=False,control=False):
    w=load(d)
    st=cpu()
    for j in range(k0,k1):
        path=P/f'first{j:02d}.json.gz'
        start=10000*j;end=min(10000*(j+1),len(w))
        if control:
            rows=json.load(gzip.open(path))['checked']['data']
            ids=list(range(start,end,401))
            ans=test(exe,ids,c,w)
            assert ans==[rows[i-start]for i in ids]
            print(j,len(ids),'scalar pass')
            continue
        s=cpu()
        data=[]
        for k in range(start,end,1000):
            ids=list(range(k,min(end,k+1000)))
            data.extend(test(exe,ids,c,w))
        tail=[start+i for i,r in enumerate(data)if not good(r,c)]
        q=dict(start=start,end=end,cfg=c,data=data,tail=tail)
        if record:
            assert not path.exists()
            obj=dict(cpu=cpu()-s,checked=q)
            path.write_bytes(gzip.compress(json.dumps(obj).encode(),mtime=0))
        else:assert json.load(gzip.open(path))['checked']==q
        print(j,len(data),len(tail),cpu()-st,flush=True)
        if record and cpu()-st>260:break
    print('CPU seconds',round(cpu()-st,3),'peak child KiB',resource.getrusage(-1).ru_maxrss)
if __name__=='__main__':
    if not __debug__:raise SystemExit(2)
    run(Path(sys.argv[1]),Path(sys.argv[2]),int(sys.argv[3]),int(sys.argv[4]),
        '--record'in sys.argv,'--control'in sys.argv)
