from zero import *
def rates(t,record):
    st=cpu()
    p=json.loads((D/'positive.json').read_bytes())['checked'];pr.prep(t)
    out=[]
    for n,a,M,k,_,_,K,h in p:
        raw=(t/f's{n}-{a}').read_bytes();assert hashlib.sha256(raw).hexdigest()==h
        z=raw.splitlines();N=min(K,260)
        if not N:continue
        w=[list(map(int,z[(2*i+1)*K//(2*N)].split()[1:]))for i in range(N)]
        t0=cpu();x=pr.run(t,w,list(range(N)),[48000,19,1,4])
        out.append([[n,a,N,len(x[-1]),hashlib.sha256(json.dumps(x).encode()).hexdigest()],cpu()-t0])
    obj=dict(rows=out,cpu=cpu()-st);f=D/'rates.json'
    if record:f.write_text(json.dumps(obj,indent=1)+'\n')
    else:assert [r[0]for r in json.loads(f.read_bytes())['rows']]==[r[0]for r in out]
    print(sum(x[0][2]for x in out),sum(x[0][3]for x in out),sum(x[1]for x in out))
if __name__=='__main__':rates(Path(sys.argv[1]),'--record'in sys.argv)
