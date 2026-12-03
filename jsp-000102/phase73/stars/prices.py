from pathlib import Path
import subprocess,gzip,struct,json,hashlib,resource,time,tempfile,sys
D=Path(__file__).resolve().parent
def cpu():
    r=resource.getrusage(resource.RUSAGE_CHILDREN)
    return time.process_time()+r.ru_utime+r.ru_stime
def main():
    if not __debug__:raise RuntimeError('assertions needed')
    t=cpu()
    a=D.parent/'atlas';b=D.parents[1]/'phase64/census'
    s=[gzip.decompress((a/f'u{k}.gz').read_bytes())for k in range(18,22)]
    for n in (131,132):
        g=json.load(gzip.open(b/f'atlas{n}.json.gz'))['graphs']
        s.append(b''.join(struct.pack('<8I',*x[:7],0)for x in g))
    src=D/'prices.cpp'
    with tempfile.TemporaryDirectory() as tmp:
        e=Path(tmp)/'scan'
        subprocess.run(['g++','-O3','-march=native','-std=c++20',src,'-o',e],check=True)
        hist=[list(map(int,x.split()))for x in subprocess.check_output([e],input=b''.join(s),timeout=25).splitlines()]
    totals=[[sum(r[j]for r in hist if r[0]==k) for j in (3,4)]for k in (130,131,132)]
    assert [p for p,q in totals]==[1311829,12114,122]
    data=dict(checked=dict(inputs=[hashlib.sha256(x).hexdigest()for x in s],hist=hist,totals=totals),
              cpu_s=round(cpu()-t,3),peak_child_kib=resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss)
    f=D/'prices.json'
    if '--record'in sys.argv:f.write_text(json.dumps(data,indent=2)+'\n')
    assert json.loads(f.read_text())['checked']==data['checked']
    print(data)
if __name__=='__main__':main()
