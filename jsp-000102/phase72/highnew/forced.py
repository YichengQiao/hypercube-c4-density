from spectra import *
def solve(o):
    t=cpu()
    F=charts(131);N=list(near())
    ids=list(range(o.start,o.stop))
    rows=[[len(F)],*F]+[[i,N[i][0],*N[i][2][0],*N[i][2][1]]for i in ids]
    text=(D/'spectra.cpp').read_text().split(' long cross=')[0].replace('#include "joint.h"', '#include "joint.h"\n#include "forced.hpp"')+(D/'forced_tail.cpp').read_text()
    with tempfile.TemporaryDirectory()as td:
        exe=Path(td)/'go'
        subprocess.run(['g++','-O3','-march=native','-std=c++20','-I'+str(D),'-x','c++','-','-o',exe],input=text.encode(),check=True)
        try:
            r=subprocess.run([exe],input='\n'.join(' '.join(map(str,r))for r in rows).encode(),timeout=o.time,check=True,stdout=subprocess.PIPE)
            data=r.stdout
        except subprocess.TimeoutExpired as e:data=e.stdout
        fields='id tests min_single min_pair spectra possible combinations fit85 fit36 nodes open'.split()
        records=[dict(zip(fields,map(int,l.split()),strict=True))for l in data.decode().splitlines()]
        assert records and [x['id']for x in records]==ids[:len(records)]
        cost=round(cpu()-t,3)
        rec=dict(checked=records,cpu_s=cost,peak_child_kib=resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss)
        path=D/f'forced-{o.start}-{o.start+len(records)}.json'
        if o.record:path.write_text(json.dumps(rec,indent=1)+'\n')
        else:assert len(ids)==len(records)and json.loads(path.read_text())['checked']==records
        print(rec)
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--start',type=int,default=1);p.add_argument('--stop',type=int,default=3)
    p.add_argument('--time',type=int,default=None);p.add_argument('--record',action='store_true')
    solve(p.parse_args())
