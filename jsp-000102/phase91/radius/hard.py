from discover import *
if __name__=="__main__":
    t=Path(sys.argv[1]);k=int(sys.argv[2]);ids=json.load(gzip.open(t/f'p{k-1}.gz'))['checked'][-1]
    W=[w for _,w in json.load(gzip.open(D/'geometry.gz'))['words']]
    while len(ids)>1 and k<8+int(sys.argv[3]):
        st=cpu()
        cfg=[45000000,24,[3,1,2,1,6,5,1,1,104,105,101,1,1][k-8],[303,101,404,301,303,102,400,104,303,402,202,103,203][k-8]]
        z=run(t,W,[i for i in ids if i!=361],cfg)
        z[1].insert(0,[361,[]]);z[2].insert(0,361)
        ids=z[2];print(k,z,cpu()-st,flush=True)
        store(t/f'p{k}.gz',dict(cpu=cpu()-st,checked=z));k+=1
