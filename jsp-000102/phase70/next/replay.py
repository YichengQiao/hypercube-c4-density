from joins import verify,inputs
from models import D,read,cpu,subprocess,tempfile,Path,sha,gzip,json,sys
import time,resource
J=D.parents[1]
sys.path.insert(0,str(D.parent/'deg'))
from make import data

def run():
    book=read(D.parent/'balanced.json.gz')['charts']
    spectra=sorted({tuple(r['q']) for r in book if r['sat']})
    assert len(spectra)==11
    graph=verify()
    header=(D.parent/'deg/extend.cpp').read_text().split('void pairup()')[0]
    needle='  return out;\n}'
    assert header.count(needle)==1
    # Audit the augmenting paths by checking the actual edge endpoints,
    # their layer membership and disjointness. No optimality is needed.
    header=header.replace(needle,"""  uint32_t used=0;
  for(int j=0;j<32;j++) if (mate[j]>=0){
     int i=mate[j],t=i^j,dim=__builtin_ctz(t);
     assert(N(t)==1);
     uint32_t bit=(1u<<i)|(1u<<j);
     assert(!(bit&used) && ((B&bit)==bit));
     used|=bit;
     assert(((d[dim]&e[dim])>>del(j,dim))&1);
  }
  assert(N(used)==2*out);
  return out;
}""")
    with tempfile.TemporaryDirectory() as scratch:
        path=Path(scratch)
        (path/'common.h').write_text(header)
        for name in ('joint','link'):
            subprocess.run(['g++','-std=c++17','-O3','-march=native','-I',path,D/(name+'.cpp'),'-o',path/name],check=True)
        st=str(len(spectra))+'\n'+''.join(' '.join(map(str,q))+'\n'for q in spectra)+data()
        far=subprocess.check_output([path/'joint'],input=st,text=True).splitlines()
        assert all(l.endswith(' 0')for l in far if l.startswith('low '))
        table=inputs(far,graph)
        hist=subprocess.check_output([path/'link'],input=table,text=True).splitlines()
    hist={int(a):int(b)for l in hist for a,b in [l.split()]}
    assert sum(hist.values())==32768 and min(hist)==57
    sources=['phase68/next12/labelled.py','phase64/census/atlas131.json.gz','phase64/census/atlas132.json.gz','phase70/deg/make.py','phase70/deg/extend.cpp','phase70/balanced.json.gz','phase69/middle/terminal.py','phase70/near/near.py','../proof/q6_recheck/drat-trim.c']
    sources+=['phase70/next/'+n for n in ['models.py','models.json.gz','replay.py','joins.py','joint.cpp','link.cpp']]
    return dict(placements=hist,far=far,edge_table_hash=sha(table.encode()),spectra=spectra,
                sha256={n:sha((J/n).read_bytes())for n in sources})

if __name__=='__main__':
    t=cpu();w=time.perf_counter()
    result=json.loads(json.dumps(run()))
    log=dict(checked=result,cpu_s=round(cpu()-t,3),wall_s=round(time.perf_counter()-w,3),
             child_kib=resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss)
    path=D/'receipt.json'
    if '--record'in sys.argv:path.write_text(json.dumps(log,indent=2)+'\n')
    else:assert result==json.loads(path.read_bytes())['checked']
    print(result['placements'],log['cpu_s'],log['wall_s'],log['child_kib'])
