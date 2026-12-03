from project import *
from cores import seal
def source():
 old=(J/'phase71/column/quota.cpp').read_text().replace('holes>8','holes>9')
 s=old.split(' int n;if(scanf("%d",&n)!=1)return 2;\n for(int ix=')[0].replace('int main()', 'int load()')+' return 0;}\n'
 rate=(D/'project.h').read_text().split('int main(')[0]
 pre=(D.parent/'direct/all.cpp').read_text().split('int main(int argc')[0]
 return pre+'\n#include<immintrin.h>\nnamespace Cut {\n'+s[s.index('using M='):]+rate+'}\n'+(D/'pair.h').read_text()
def pack():
 alls=payload().decode().splitlines()
 cut=alls.index('1026');assert alls[cut-10]=='9'
 high=[g[:6]for g in load(J/'phase64/census/atlas132.json.gz')['graphs'] if 25 in map(int.bit_count,g[:6])]
 return ('\n'.join(alls[:cut]+['4']+[' '.join(map(str,r))for r in high])+'\n').encode()
def run(o):
 t=cpu();p=o.work;src=source();dat=pack();exe=p/'pair'
 if not exe.exists() or o.force:
    subprocess.run(['g++','-I'+str(D),'-O3','-march=native','-std=c++20','-x','c++','-','-o',exe],input=src.encode(),check=True)
 assert seal(p/'full')==load(D/'coresfull.json')['checked']['stream']
 name=f'pair{o.step}_{o.sector}';out=p/name
 t0=cpu();r=subprocess.run([exe,p/'full',str(o.step),str(o.sector),out,str(int(o.group))],input=dat,capture_output=True,timeout=o.cap)
 print(cpu()-t0,r.stderr[:250],r.stdout[:1000]);r.check_returncode()
 v=[list(map(int,row.split()))for row in r.stdout.splitlines()]
 assert sum(x[4]for x in v)*8==out.stat().st_size
 ck=dict(rows=v,source=hashlib.sha256(src.encode()).hexdigest(),sha=seal(out))
 obj=dict(checked=ck,cpu_s=cpu()-t,loop=cpu()-t0)
 file=D/(name+'.json')
 if o.record:file.write_text(json.dumps(obj,indent=2)+'\n')
 else:assert load(file)['checked']==ck
if __name__=='__main__':
 p=argparse.ArgumentParser();p.add_argument('work',type=Path)
 p.add_argument('--step',type=int,default=1);p.add_argument('--sector',type=int,default=-1)
 p.add_argument('--cap',type=int,default=75);p.add_argument('--record',action='store_true')
 p.add_argument('--group',action='store_true');p.add_argument('--force',action='store_true');run(p.parse_args())
