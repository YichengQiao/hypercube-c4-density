"""Check integer prices for parallel-face slot capacities, after optional LP fitting."""
import pathlib,itertools,json,gzip,sys,time,collections
D=pathlib.Path(__file__).resolve().parent;J=D.parents[1]
read=lambda f:json.loads(gzip.decompress(f.read_bytes()))['checked']
slots=[(i,x,x|1<<i)for i in range(6)for x in range(64)if not x>>i&1]
raw=iter(map(int,(J/'phase63/transfer/caps.txt').read_text().split()))
table={i:list(itertools.islice(raw,1<<(1<<i)))for i in range(1,5)}
C=[80,85,90,95,100,101,104,107,108,109,110,111]+[112]*4
faces=[]
for s in range(1,63):
    if s.bit_count()<2:continue
    for t in range(64):
        if s&t:continue
        vs=[j for j in range(64)if j&~s==t]
        es=[i for i,(_,x,y)in enumerate(slots)if x in vs and y in vs]
        faces.append((s.bit_count(),vs,es))
def args(h,goal=None):
    u=[1+int((h>>x|h>>y)&1)for _,x,y in slots]
    b=[]
    for d,v,e in faces:
        w=sum(1<<i for i,x in enumerate(v)if h>>x&1)
        b.append(C[w.bit_count()]if d==5 else table[d][w])
    return u,b+([]if goal is None else list(goal))
def edges(j):
    if j<len(faces):return faces[j][2]
    start=(j-len(faces))*32
    return list(range(start,start+32))
def evaluate(h,p,goal=None):
    caps,b=args(h,goal);a=[100000]*192;c=0
    for j,v in p:
        assert v>=0
        c+=b[j]*v
        for i in edges(j):a[i]-=v
    return (c+sum(max(0,u)*w for u,w in zip(a,caps)))//100000
def engine(quota=False):
    sys.path.insert(0,str(J/'phase33/transfer/.solver'))
    import highspy
    z=highspy.Highs();z.setOptionValue('output_flag',False);z.setOptionValue('threads',1)
    for i in range(192):z.addCol(1,0,2,0,[],[])
    for _,_,e in faces:z.addRow(0,999,len(e),e,[1]*len(e))
    if quota:
        for i in range(6):z.addRow(0,999,32,edges(len(faces)+i),[1]*32)
    z.setMaximize()
    def fit(h,goal=None,box=None):
        u,b=args(h,goal)
        for j,w in enumerate(u):z.changeColBounds(j,*(box[j]if box is not None else (0,w)))
        for j,w in enumerate(b):z.changeRowBounds(j,-1e10,w)
        z.run()
        return [[j,round(a*1e5)]for j,a in enumerate(z.getSolution().row_dual)if a>0]
    return fit
def run():
    begin=time.process_time();rec='--record'in sys.argv
    z=sorted({row[0] for k in range(37,42)for row in read(D/f'near{k}.json.gz')['rows']})[::127]
    f=D/'lp.json.gz';out=[]
    if rec:fit=engine()
    else:ref=read(f)
    for i,h in enumerate(z):
        p=fit(h)if rec else ref[i][2]
        out.append([h,evaluate(h,p),p])
    if rec:f.write_bytes(gzip.compress(json.dumps(dict(checked=out,cpu_s=time.process_time()-begin),separators=(',',':')).encode(),mtime=0))
    else:assert ref==out
    print(collections.Counter(r[1]for r in out),time.process_time()-begin)
if __name__=='__main__':run()
