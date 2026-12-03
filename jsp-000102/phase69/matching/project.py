"""Rebuild the full directional projection at a least ordinary column of 38."""
from pathlib import Path
from collections import Counter
import gzip, hashlib, importlib.util, itertools, json, resource, subprocess, sys, tempfile, time
D=Path(__file__).resolve().parent; J=D.parents[1]
def module(name,path):
    spec=importlib.util.spec_from_file_location(name,path);m=importlib.util.module_from_spec(spec);spec.loader.exec_module(m);return m
def cpu():
    c=resource.getrusage(resource.RUSAGE_CHILDREN);return time.process_time()+c.ru_utime+c.ru_stime
def far():
    graphs=json.loads(gzip.decompress((J/'phase64/census/atlas132.json.gz').read_bytes()))['graphs']
    typ=sorted({tuple(sorted(v.bit_count() for v in row[:6])) for row in graphs})
    spec={}
    for i,p in enumerate(typ):
        for j in range(i,len(typ)):
            for w in set(itertools.permutations(typ[j])):
                out=tuple(sorted(85-x-y for x,y in zip(p,w)))
                if out[0]==38 and out[-1]<=44:
                    spec.setdefault(out,set()).add((i,j))
    return typ,sorted(spec),spec
def dump(data):return json.dumps(data,separators=(',',':')).encode()
def main():
    start=cpu(); base=module('base',J/'phase68/next12/slices.py')
    typ,spec,cross=far();assert all(sum(v)==246 for v in spec)
    data=(J/'phase63/transfer/caps.txt').read_bytes()+b'\n'+str(len(spec)).encode()+b'\n'+''.join(' '.join(map(str,v))+'\n' for v in spec).encode()
    with tempfile.TemporaryDirectory() as tmp:
        td=Path(tmp);(td/'c.cpp').write_text(base.source(False));subprocess.run(['g++','-std=c++20','-O3','-mbmi2',td/'c.cpp','-o',td/'c'],check=True)
        r=subprocess.run([td/'c'],input=data,capture_output=True,check=True)
    lines=sorted(set(tuple(map(int,x.split())) for x in r.stderr.splitlines()))
    tally=Counter((i,(h&0xffffffff).bit_count()) for i,h,*e in lines)
    ck=dict(types=typ,spectra=[dict(e=v,pairs=sorted(cross[v]),projections=[tally[i,k] for k in (4,5,6)]) for i,v in enumerate(spec)],raw_sha256=hashlib.sha256(dump(lines)).hexdigest(),rows=len(lines))
    ck=json.loads(dump(ck));cost=round(cpu()-start,3)
    if '--record' in sys.argv:
        (D/'project.json').write_text(json.dumps(dict(checked=ck,cpu_seconds=cost),indent=1)+'\n');(D/'boards.json.gz').write_bytes(gzip.compress(dump(lines),mtime=0))
    else:
        assert json.loads((D/'project.json').read_bytes())['checked']==ck and json.loads(gzip.decompress((D/'boards.json.gz').read_bytes()))==list(map(list,lines))
    print('spectra',len(spec),'labelled rows',len(lines),'unique holes',len({r[1] for r in lines}),'cpu',cost,flush=True)
    print([(q['e'],q['projections']) for q in ck['spectra']])
if __name__=='__main__':main()

