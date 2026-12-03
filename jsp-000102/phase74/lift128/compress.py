"""Align and group all surviving 102-promotable 107-saturated prism records."""
from generate import *
import align,fit
parts=('0-729','729-65729')
def run(o):
    t=cpu();wall=time.monotonic()
    data=lines([sorted(banks()[1])])
    files=[Path(o.raw+str(i))for i in range(2)]
    expected=[read(P/('cores'+i+'.json'))['checked']for i in parts]
    assert [stamp(f)for f in files]==[v['stamp']for v in expected]
    n=sum(sum(r['totals'][:3])for r in expected)
    with tempfile.TemporaryDirectory()as td:
        exe=Path(td)/'run';s=align.build();compile(s.replace('3800000',str(n)),exe)
        tmp=Path(td)/'aligned'
        with tmp.open('wb')as f:
            p=subprocess.run([exe,*files],input=data,stdout=f,stderr=subprocess.PIPE,check=True,timeout=45)
        stats=list(map(int,p.stderr.split()))
        assert stats[0]==n
        proc=fit.method()if o.fit else (D/'group.cpp').read_text()
        compile(s.split('int main(')[0]+proc.replace('3743096',str(n)),exe)
        result=subprocess.check_output([exe,'12',tmp,o.out],input=data,timeout=55)
        rows=[list(map(int,x.split()))for x in result.splitlines()]
        link=Path(str(o.out)+'-map')
        compile((D/'verify.cpp').read_text().replace('assert(argc==7)','assert(argc==5)'),exe)
        validated=list(map(int,subprocess.check_output([exe,o.out,link,*files],timeout=60).split()))
        sums=list(map(sum,zip(*rows)))
        assert sums[:2]==[stats[2],n]and validated[:2]==sums[1:3]
        ck=dict(aligned=stamp(tmp),stats=stats,rows=rows,sums=sums,checked_map=validated,cores=stamp(o.out),link=stamp(link))
    info=dict(checked=ck,cpu_s=cpu()-t,wall_s=time.monotonic()-wall,peak_kib=resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss)
    file=P/('fit.json'if o.fit else 'group.json')
    if o.record:file.write_text(json.dumps(info,indent=1)+'\n')
    if file.exists():assert read(file)['checked']==ck
    print(info)
if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('raw');p.add_argument('out',type=Path)
    p.add_argument('--fit',action='store_true');p.add_argument('--record',action='store_true')
    run(p.parse_args())
