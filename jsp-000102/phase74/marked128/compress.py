from pair import *
def comp():
 s=(D.parent/'direct/merge.cpp').read_text().split('int main(int ac')[0]
 s=s.replace('#include "trees.hpp"', '#include "../direct/trees.hpp"').replace('int n=247;', 'int n=246;')
 raw=(D.parent/'direct/all.cpp').read_text()
 return s+raw[raw.index('G raw('):raw.index('using Label=')]+(D/'compress.h').read_text()
def run(o):
 t=cpu();p=o.work;s=comp();exe=p/'cmp';name=f'pair1_{o.sector}';prefix=f'c{o.sector}-{o.bound}'
 ref=load(D/(name+'.json'))['checked']
 assert seal(p/name)==ref['sha'] and seal(p/'full')==load(D/'coresfull.json')['checked']['stream']
 if not exe.exists()or o.force:subprocess.run(['g++','-I'+str(D),'-O3','-march=native','-std=c++20','-x','c++','-','-o',exe],input=s.encode(),check=True)
 dat=b'\n'.join(pack().splitlines()[-4:])+b'\n'
 dest=p/prefix
 with dest.open('wb')as f:
    r=subprocess.run([exe,p/'full',p/name,str(o.bound)],input=dat,stderr=subprocess.PIPE,stdout=f,check=True,timeout=o.cap)
 stat=list(map(int,r.stderr.split()));assert stat[0]==ref['rows'][0][4] and sum(stat[1:4])==ref['rows'][0][5]
 ck=dict(stat=stat,source=hashlib.sha256(s.encode()).hexdigest(),sha=seal(dest))
 obj=dict(checked=ck,cpu_s=cpu()-t,rss_kib=resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss);print(obj)
 file=D/(prefix+'.json')
 if o.record:file.write_text(json.dumps(obj,indent=2)+'\n')
 else:assert load(file)['checked']==ck
if __name__=='__main__':
 p=argparse.ArgumentParser();p.add_argument('work',type=Path);p.add_argument('sector',type=int);p.add_argument('--bound',type=int,default=13)
 p.add_argument('--cap',type=int,default=100);p.add_argument('--force',action='store_true')
 p.add_argument('--record',action='store_true');run(p.parse_args())
