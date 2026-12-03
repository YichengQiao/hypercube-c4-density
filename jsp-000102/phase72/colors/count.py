from rep import *
def entries():
    gs=small()
    r=json.loads(gzip.decompress((D/'small.json.gz').read_bytes()))
    return [(h,gs[h][i])for h,i,*_ in r]
def run(skip,output):
    start=cpu()
    data=entries()
    rows=[]
    for k,(h,w)in enumerate(data):
        if k%skip:continue
        rows.append(str(k)+' '+''.join(str(w>>(2*i)&3)for i in range(192)))
    with tempfile.TemporaryDirectory()as t:
        exe=Path(t)/'count'
        subprocess.run(['g++','-std=c++20','-O3','-march=native',D/'count.cpp','-o',exe],check=True)
        res=subprocess.check_output([exe],input='\n'.join(rows).encode())
    r=[list(map(int,row.split()))for row in res.splitlines()]
    print(len(r),list(map(sum, zip(*r)))[1:],max(v[3]for v in r),round(cpu()-start,3))
    if output:Path(output).write_bytes(gzip.compress(json.dumps(r).encode(),mtime=0))
if __name__=='__main__':run(int(sys.argv[1]),sys.argv[2]if len(sys.argv)>2 else '')
