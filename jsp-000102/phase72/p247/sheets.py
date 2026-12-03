"""Classify only the 124-edge sheet, without a designated axis."""
from maxima import *
def run():
    start=cpu()
    allowed=set()
    for c in read(D/'atlas.json.gz')['checked']:
        for w,_,dels in c['reps']:
            value=int(w,16)
            for shift in (0,64):
                if all(i>=0 and bonds[i][0]//64==shift//64 for i,_ in dels):continue
                g=[0]*6
                for i,(x,y)in enumerate(bonds):
                    if not shift<=x<shift+64 or not(value>>i&1):continue
                    d=(x^y).bit_length()-1;z=x-shift
                    g[d]|=1<<((z%(2**d))|((z>>(d+1))<<d))
                if sum(x.bit_count()for x in g)==124:allowed.add(tuple(g))
    data=[]
    for g in sorted(allowed):
        cols=[]
        for i in [0,16]:
            cols.extend([sum(((g[k]>>i)&65535)<<(16*k)for k in range(4)),(g[4]>>i)&65535])
        data.append(' '.join(map(str,cols+[g[-1]])))
    with tempfile.TemporaryDirectory()as d:
        subprocess.run(['g++','-O3','-std=c++20',J/'phase64/census/canon.cpp','-o',d+'/c'],check=True)
        r=subprocess.check_output([d+'/c'],input='\n'.join(data).encode())
    rows=[list(map(int,line.split()))for line in r.splitlines()]
    assert sum(row[-1]for row in rows)==len(data)
    out=dict(checked=rows,cpu_s=round(cpu()-start,3))
    if '--record'in sys.argv:(D/'sheets.json.gz').write_bytes(gzip.compress(json.dumps(out).encode(),mtime=0))
    else:assert read(D/'sheets.json.gz')['checked']==rows
    print(len(rows),collections.Counter(tuple(sorted(x.bit_count()for x in r[:6]))for r in rows),out['cpu_s'])
if __name__=='__main__':run()
