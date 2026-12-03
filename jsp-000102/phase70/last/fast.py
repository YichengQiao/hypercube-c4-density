from check import D,J,read,decode
import sys,tempfile,subprocess,json,time,resource,argparse
from pathlib import Path
sys.path.insert(0,str(D.parent/'deg'))
from make import data
def main():
    ap=argparse.ArgumentParser();ap.add_argument('--record',action='store_true');ap.add_argument('--count',action='store_true')
    args=ap.parse_args();wall=time.monotonic()
    upper=J/'phase69/near248'
    atlas=read(upper/'catalogue.json.gz')['checked']['representatives']
    specs=read(upper/'classes.json.gz')
    rows=[]
    for k,w,_ in atlas:
        rows+=decode(int(specs[k][0],16),int(w,16))
    q=json.loads((J/'phase63/nextfaces/high-five.json').read_bytes())
    assert len(q)==557 and len(rows)==22200
    rows.extend([((w>>(i*16))%65536).bit_count() for i in range(5)] for n,w,m in q)
    inp=''.join(' '.join(map(str,r))+'\n'for r in rows)+data()
    results={}
    with tempfile.TemporaryDirectory() as temp:
        exe=Path(temp)/'a'
        subprocess.run(['g++','-O3','-std=c++20','-march=native',D/'fast.cpp','-o',exe],check=True)
        for c,z in ((107,42),(107,40),(106,40)):
            cmd=[exe,str(c),str(z)]+(['count']if args.count else [])
            results[f'{c}-{z}']=res=subprocess.check_output(cmd,text=True,input=inp).splitlines()
            print(c,z,res,flush=True)
    rs=resource.getrusage(resource.RUSAGE_CHILDREN)
    stats=dict(cpu_s=round(time.process_time()+rs.ru_stime+rs.ru_utime,3),wall_s=round(time.monotonic()-wall,3),peak_child_kib=rs.ru_maxrss)
    print(stats)
    if not args.count:
        total=0
        for lines in results.values():
            for row in lines[-2:]:
                cells=row.split();buckets=list(map(int,cells[5:]))
                assert cells[0]=='families' and cells[2]=='placements' and cells[4]=='buckets'
                assert sum(buckets)==int(cells[3]) and buckets[-1]==0
                total+=sum(buckets)
        assert total==1434525696
        fname=D/'fast.json'
        if args.record:fname.write_text(json.dumps(dict(results=results,usage=stats),indent=2)+'\n')
        else:assert results==json.loads(fname.read_bytes())['results']
if __name__=='__main__':main()

