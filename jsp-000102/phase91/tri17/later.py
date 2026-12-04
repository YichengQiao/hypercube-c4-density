from sweep91 import *
def top(t):
    st=cpu();w=W(t);ids=[];d={}
    for k in range(27):
        z=t/f'b{k}.gz'
        if not z.exists():continue
        f=load(z);cfg,rows,r=f['checked'];ids.extend(r)
        d[k]=(len(rows),len(r),round(f['cpu'],2))
    print(len(ids),d,flush=True)
    return ids
def pilot(t):
    w=W(t);ids=top(t);ids=ids[::max(1,len(ids)//170)]
    cfgs=[[310000,21,1,0],[260000,21,1,-2],[800000,21,1,4],[400000,21,3,2]]
    for cfg in cfgs:
        st=cpu();x=work(t,w,ids,cfg);dt=cpu()-st
        print(cfg,len(ids),len(x[2]),dt,flush=True)
def runlate(t,tag,k,cfg,start=0,finish=None):
    st=cpu();w=W(t)
    if k==0:
        ids=top(t)[start:finish]
    else:
        ids=load(t/f'{tag}{k-1}.gz')['checked'][2]
    b=t/f'{tag}{k}.gz';assert not b.exists()
    x=work(t,w,ids,cfg)
    print(tag,k,cfg,len(ids),len(x[2]),cpu()-st,flush=True)
    store(b,dict(checked=x,cpu=cpu()-st))
if __name__=='__main__':
    t=Path(sys.argv[1]);op=sys.argv[2]
    if op=='pilot':pilot(t)
    elif op=='top':top(t)
    else:runlate(t,op,int(sys.argv[3]),list(map(int,sys.argv[4:8])),*map(int,sys.argv[8:]))
