"""Compare each ordered primary pass count against the alternate implementation."""
from pathlib import Path
import gzip,hashlib,json,sys
D=Path(__file__).resolve().parent
def read(fn):
    return json.loads(gzip.decompress(fn.read_bytes()) if fn.suffix=='.gz' else fn.read_bytes())
def check(w,k):
    name='c'+str(k)
    other=read(D.parent/'marked128'/('far'+name+'-13.json'))['checked']
    actual=read(D/(name+'.json.gz'))['checked']
    assert actual['step']==1 and actual['loss']==[0,250]
    row,=actual['rows'].values()
    assert actual['source']==other['input'] and row['n']==other['rows']
    assert row['stats'][-3:-1]==other['sums'][:2] and not other['missing']
    a=hashlib.sha256();b=hashlib.sha256()
    with (w/(name+'-'+str(k)+'.out')).open('rb') as f:
        for line in f:
            a.update(line)
            parts=line.split()
            b.update(b' '.join([parts[0],parts[-3],parts[-2]])+b'\n')
    assert a.hexdigest()==row['sha'] and b.hexdigest()==other['sha']
    return [row['n'],other['sums'],a.hexdigest(),b.hexdigest()]
if __name__=='__main__':
    result={str(k):check(Path(sys.argv[1]),k)for k in range(1,9)}
    dst=D/'comparison.json'
    if '--record'in sys.argv:dst.write_text(json.dumps(result,indent=1)+'\n')
    assert read(dst)==result
    print('Compared',sum(r[0] for r in result.values()))
