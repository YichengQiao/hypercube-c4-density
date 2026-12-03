from trial import *
def run(t,v,seq):
    rows=json.load(gzip.open(D/f'sample{v}.gz'))['checked'][3]
    data=[];times=[];tail=rows
    os.environ['FIRST_FIT']='1'
    for cfg in seq:
        if not tail:break
        r,d=test(t,'quick',tail,cfg)
        times.append(d);data.append([cfg,r]);active=set(r[-1]);tail=[x for x in tail if x[0] in active]
    del os.environ['FIRST_FIT']
    return data,times
seq=[[3000,16,1,0],[40000,18,2,0],[90000,19,1,0],[110000,21,3,4],[240000,22,0,0],[800000,23,1,4]]
if __name__=='__main__':
    v=int(sys.argv[2]);q,dt=run(Path(sys.argv[1]),v,seq)
    save('adapt'+str(v),dict(checked=q,cpu=dt))
