from check import D,J,near
import sys,tempfile,subprocess,json,time,resource,argparse
from pathlib import Path
sys.path.insert(0,str(D.parent/'deg'))
from make import data
def main():
    p=argparse.ArgumentParser();p.add_argument('--count',type=int,default=448);p.add_argument('--record',action='store_true')
    p.add_argument('--C',type=int,default=107,choices=[106,107])
    p.add_argument('--first',type=int,default=0);p.add_argument('--last',type=int,default=9999)
    args=p.parse_args()
    t=time.monotonic()
    rows=near(40,True)
    assert len(rows)==448
    q=json.loads((J/'phase63/nextfaces/high-five.json').read_bytes())
    assert len(q)==557
    rows.extend([((w>>(i*16))%65536).bit_count() for i in range(5)] for n,w,m in q)
    inp=''.join(' '.join(map(str,r))+'\n'for r in rows)+data()
    with tempfile.TemporaryDirectory()as d:
        exe=Path(d)/'test'
        subprocess.run(['g++','-O3','-std=c++20','-march=native',D/'mixed.cpp','-o',exe],check=True)
        s=subprocess.check_output([exe,str(args.count),str(args.C),str(args.first),str(args.last)],text=True,input=inp)
    x=resource.getrusage(resource.RUSAGE_CHILDREN)
    r=dict(rows=s.splitlines(),count=args.count,cpu_s=round(time.process_time()+x.ru_stime+x.ru_utime,3),wall_s=round(time.monotonic()-t,3))
    if args.count<0:
        counts=[int(line.split()[1])for line in r['rows']]
        print(sum(counts),sum(x>0 for x in counts),len(counts),r['cpu_s'])
    else:print(str(r)[:800])
    file=D/f'mixed{args.count}.json'
    if (args.C,args.first,args.last)!=(107,0,9999):file=D/f'mix-{args.C}-{args.count}-{args.first}-{args.last}.json'
    if (args.C,args.first,args.last,args.count)==(107,0,9999,448):
        assert max(int(q).bit_count()for line in data().splitlines()if line.startswith('132 ')for q in line.split()[2:])==25
        for line in r['rows']:
            a=line.split()
            if a[0]=='open':
                assert a[6]==a[7] and 32-int(a[6])>25
            else:assert int(a[7])==0
    if args.record:file.write_text(json.dumps(r,indent=2)+'\n')
    else:assert r['rows']==json.loads(file.read_bytes())['rows']
if __name__=='__main__':main()

