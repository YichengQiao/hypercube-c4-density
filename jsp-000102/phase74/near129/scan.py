"""All 129 graphs with a distinguished size-26 direction."""
from pathlib import Path
import argparse,gzip,json,hashlib,struct,subprocess,resource,sys,tempfile
D=Path(__file__).resolve().parent
J=D.parents[1]
sys.path.insert(0,str(J/'phase72/min21'))
import layers,layers54
from layers import cpu
C=J/'phase64/census'
def build(i):
    s=(layers if i==53 else layers54).code()
    s=s.replace('target==130','target==129')
    if i==54:s=s.replace('a<=54;a++','a<=55;a++').replace('b=55;b<=55','b=55;b<=56')
    s=s.replace('if(w!=Sig{21,21,21,23,23}&&w!=Sig{21,21,21,21,25}&&w!=Sig{21,22,22,22,22})continue;',
                'if(w[4]!=26)continue;')
    s=s.replace('if(lower(a,b))','if(lower(a,b,32-size))').replace('lower(const Five&g,const Five&h)','lower(const Five&g,const Five&h,int k)').replace('std::popcount(x)>11','std::popcount(x)>k')
    s=s.replace('if(wt(w)=='+str(i)+')out.insert(w);',
          'if(wt(w)=='+str(i)+')for(int d=0;d<5;d++)if(std::popcount((unsigned short)(w>>(16*d)))>='+str(67-i)+'){out.insert(w);break;}')
    return s
def run(i,o,w):
    t=cpu()
    s=build(i)
    src=layers.inp()+(layers54.inp()if i==54 else b'')
    exe=w/'run'
    subprocess.run(['g++','-std=c++20','-O3','-march=native','-I'+str(C),'-x','c++','-','-o',exe],input=s.encode(),check=True)
    path=w/f'{i}.txt'
    with path.open("wb")as f:
        p=subprocess.run([exe,'129',str(o.stride),str(int(o.stride>1))],input=src,stdout=f,stderr=subprocess.PIPE,timeout=o.time,check=True)
    print(i,p.stderr.decode(),cpu()-t,flush=True)
    diag=[x.split() if x.startswith('anchored')else x.split()[:-1]for x in p.stderr.decode().splitlines()]
    with path.open('rb')as f:sha=hashlib.file_digest(f,'sha256').hexdigest()
    report=dict(checked=dict(source=hashlib.sha256(s.encode()).hexdigest(),input=hashlib.sha256(src).hexdigest(),stats=diag,sha=sha),cpu_s=round(cpu()-t,3),peak_kib=resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss)
    dest=D/f'{i}.json'
    if o.stride==1:
        if o.record:dest.write_text(json.dumps(report,indent=2)+'\n')
        assert json.loads(dest.read_bytes())['checked']==report['checked']
if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('work',type=Path)
    p.add_argument('--parts',type=int,nargs='+',default=[53,54])
    p.add_argument('--time',type=int,default=100)
    p.add_argument('--stride',type=int,default=1)
    p.add_argument('--record',action='store_true')
    args=p.parse_args()
    args.work.mkdir(exist_ok=True)
    for k in args.parts:run(k,args,args.work)

