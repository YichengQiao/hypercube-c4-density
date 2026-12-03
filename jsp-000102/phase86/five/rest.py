from pilot import *
cfg0=[90000,19,1,0]
def nextstage(stage):
    if stage==0:return list(range(80000,246924))
    tail=[]
    if stage==1:
        for j in range(8):
            q=json.load(gzip.open(P/f'first{j:02d}.json.gz'))['checked']
            tail.extend(q['tail'])
    for f in sorted(P.glob(f'w{stage-1:02d}-*.gz')):
        q=json.load(gzip.open(f))['checked'];tail.extend(q['tail'])
    assert tail==sorted(set(tail))
    return tail
def batch(d,x,stage,cfg,budget):
    s=cpu();W=load(d);ids=nextstage(stage)
    assert len(ids)
    for k in range(0,len(ids),10000):
        path=P/f'w{stage:02d}-{k//10000:02d}.gz'
        if path.exists():continue
        rows=ids[k:k+10000];data=[];t=cpu()
        for b in range(0,len(rows),512):
            data.extend(test(x,rows[b:b+512],cfg,W))
        tail=[i for i,r in zip(rows,data,strict=True)if not good(r,cfg)]
        q=dict(ids=rows,cfg=cfg,data=data,tail=tail)
        m=dict(cpu=cpu()-t,checked=q)
        path.write_bytes(gzip.compress(json.dumps(m).encode(),mtime=0))
        print(path.name,len(rows),len(tail),round(cpu()-s,3),flush=True)
        if cpu()-s>budget:break
    print('CPU',round(cpu()-s,3),'peak child KiB',resource.getrusage(-1).ru_maxrss)
if __name__=='__main__':
    if not __debug__:raise ValueError
    batch(Path(sys.argv[1]),Path(sys.argv[2]),int(sys.argv[3]),
          list(map(int,sys.argv[5:])) or cfg0,int(sys.argv[4]))
