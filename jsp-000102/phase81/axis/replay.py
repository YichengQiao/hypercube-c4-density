"""Regenerate every geometric chart and rerun the unrestricted physical check."""
import hashlib
import json
import resource
import subprocess as sp
import sys
import tempfile
import time
from pathlib import Path
here=Path(__file__).resolve().parent
checks=here.parents[1]/'phase80/connected'
sys.path.insert(0,str(checks))
import field

def digest(p):
    h=hashlib.sha256()
    with p.open('rb') as f:
        for buf in iter(lambda:f.read(65536),b''): h.update(buf)
    return h.hexdigest()

def main(t):
    rows=[]
    for name in ['upper','shore','two','last','mark']:
        inp=(checks if name=='mark' else here)/(name+'.cpp')
        sp.run(['g++','-std=c++20','-O3','-march=native',str(inp),'-o',str(t/name)],check=True)
    field.make(t)
    (t/'nil').touch()
    def run(argv,inp,out):
        with (t/inp).open('rb') as f,(t/out).open('wb') as g:
            p=sp.run(list(map(str,[t/argv[0],*argv[1:]])),cwd=t,stdin=f,stdout=g,
                      stderr=sp.PIPE,check=True)
        return p.stderr.decode().splitlines()
    for defect,sizes in [(18,range(4,11)),(26,range(7,12))]:
        for n in sizes:
            out=f'b{defect}-{n}'
            log=run(['upper',n,3*n-defect//2],'nil',out)
            rows.append([defect,n,log,digest(t/out)])
            if defect==18 and n>=8: assert (t/out).stat().st_size==0
    large=[]
    for d in range(7):
        log=run(['shore',d],'nil','w')
        assert (t/'w').stat().st_size==0
        large.append(log)
    stages=[]
    for z in range(3):
        for x in range(4,8):
            y=15-z-x
            if z==2:
                log=run(['two',x],f'b18-{x}' if x>y else f'b26-{y}','w')
            else:
                log=run(['last',z,x,f'b18-{x}'],f'b26-{y}','w')
            num,live=map(int,run(['mark'],'w','m')[0].split())
            run(['field',1,20],'m','o')
            nodes,roles=0,0
            retained=[]
            words=(t/'w').read_text().splitlines()
            assert num==len(words)==int(log[-1].split()[-1])
            seen=0
            with (t/'o').open() as f:
                for line in f:
                    i,n,k,*extra=map(int,line.split())
                    assert i==seen and n>0
                    seen+=1
                    nodes+=k
                    roles+=n
                    if extra:
                        msg=f'{i} {len(extra)} {words[i]} '+' '.join(map(str,extra))+'\n'
                        test=sp.run([str(t/'field'),'1','60'],input=msg,text=True,capture_output=True,check=True)
                        row,count,cost,*tail=map(int,test.stdout.split())
                        assert i==row and count==len(extra) and not tail
                        retained.append([i,extra,cost])
            assert roles==live and seen==num
            stages.append(dict(z=z,x=x,y=y,generator=log,words=num,masks=live,nodes20=nodes,
                               deeper=retained,sha256={k:digest(t/k)for k in ['w','m','o']}))
            print(z,x,y,num,live,nodes,len(retained),flush=True)
    return dict(upper=rows,large=large,stages=stages,retained=0)

if __name__=='__main__':
    start=time.monotonic()
    with tempfile.TemporaryDirectory() as tmp: result=main(Path(tmp))
    ledger=here/'checked.json'
    if '--record' in sys.argv:
        with ledger.open('x') as out: json.dump(result,out,indent=2)
    else: assert result==json.loads(ledger.read_text())
    u=resource.getrusage(resource.RUSAGE_CHILDREN)
    print('CPU_s',round(time.process_time()+sum(u[:2]),3),'wall_s',round(time.monotonic()-start,3),'peak_child_KiB',u.ru_maxrss)
