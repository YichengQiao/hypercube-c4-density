from sample import *
def run(t,v):
    rows=json.load(gzip.open(D/f'sample{v}.gz'))['checked'][3]
    same=[160000,20,0,0]
    data=[];times=[]
    def do(ws,exe,cfg):
        r,d=test(t,exe,ws,cfg)
        times.append(d);data.append([exe,cfg,r])
        return r
    assert "FIRST_FIT" not in os.environ
    q=do(rows,'gap',same)
    for name in ('pack','opt','byte','quick'):
        r=do(rows,name,same); assert q==r
    os.environ['FIRST_FIT']='1'
    early=do(rows,'quick',same)
    del os.environ['FIRST_FIT']
    todo=set(q[-1])&set(early[-1])
    for cfg in [[250000,21,3,4],[330000,22,0,0],[330000,21,1,4]]:
        ws=[r for r in rows if r[0]in todo]
        if not ws:break
        r=do(ws,'quick',cfg);todo=set(r[-1])
    save(f'trial{v}',dict(checked=[data,sorted(todo)],cpu=times))
if __name__=='__main__':
    if not __debug__:raise ValueError
    run(Path(sys.argv[1]),int(sys.argv[2]))
