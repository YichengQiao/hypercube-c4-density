"""Parent labels use the lower prism as a fixed root throughout."""
from parent import *
from lift import banks
import argparse
def code():
    a=source().split('int main(')[0].replace('int rank27(A a,const A &b){','int rank27(A a,const A &b,int cut){')
    a=a.replace('>27)return 28;', '>cut)return cut+1;').replace('assert(n>=26);','')
    return a+(D/'roots.cpp').read_text()
def stamp(p):
    with p.open('rb')as f:return [p.stat().st_size,hashlib.file_digest(f,'sha256').hexdigest()]
def run(o):
    t=cpu();w=time.monotonic()
    ds,good=banks()
    u,v=map(int,o.mode)
    h=ds[1][v];end=min(len(h),o.end)
    data=lines([ds[0][u],h,sorted(good)])
    name=f'{u}{v}-{o.begin}-{end}'
    with tempfile.TemporaryDirectory()as td:
        exe=Path(td)/'a';compile(code(),exe)
        with o.output.open('wb')as f:
            r=subprocess.run([exe,str(u),str(v),str(o.begin),str(end)],input=data,stdout=f,stderr=subprocess.PIPE,check=True,timeout=o.timeout)
    rows=[list(map(int,l.split()[:-1]))for l in r.stderr.splitlines()]
    assert [q[0]for q in rows]==list(range(o.begin,end))
    sums=list(map(sum,zip(*rows)))[1:]
    sn=stamp(o.output);assert sn[0]==8*sum(sums[:-1])
    if not o.begin and end==len(h):
        assert sum(sums)==read(D/'lift.json')['checked'][u*2+v][2]
    checked=dict(rows=rows,rank25_up=sums,stamp=sn,bank_sha=sha(data))
    info=dict(checked=checked,cpu_s=cpu()-t,matcher_s=float(r.stderr.split()[-1]),wall_s=time.monotonic()-w,peak_kib=resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss)
    lock=D/('roots'+name+'.json')
    if o.record:lock.write_text(json.dumps(info,indent=1)+'\n')
    if lock.exists():assert read(lock)['checked']==checked
    print(sums,sn,info['matcher_s'],info['cpu_s'],info['peak_kib'])
if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('mode',choices=['00','01','10','11'])
    p.add_argument('output',type=Path)
    p.add_argument('--begin',type=int,default=0)
    p.add_argument('--end',type=int,default=99)
    p.add_argument('--timeout',type=int,default=300)
    p.add_argument('--record',action='store_true')
    run(p.parse_args())
