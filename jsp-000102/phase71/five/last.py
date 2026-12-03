from project import *
from data import inputs
from wide40 import source,header
from bothhigh import source as both
def main():
    start=cpu()
    with tempfile.TemporaryDirectory() as t:
        p=Path(t);prepare(p)
        raw=subprocess.run([p/'scan'],input=(p/'40.in').read_bytes(),capture_output=True,check=True).stdout
        saved=json.loads(gzip.decompress((D/'projection.json.gz').read_bytes()))['checked']['40']
        assert digest(raw)==saved['stage_hash'];raw=raw.splitlines()
        payload=(p/'quota.in').read_bytes()+str(len(raw)).encode()+b'\n'+b'\n'.join(x.split(b' ',1)[1]for x in raw)
        second=subprocess.run([p/'quota'],input=payload,capture_output=True,check=True).stdout
        assert digest(second)==saved['passed_hash']
        (p/'40.keep').write_bytes(b'\n'.join(raw[int(i)]for i in second.splitlines()))
        (p/'common.h').write_text((J/'phase70/deg/extend.cpp').read_text().split('void pairup()')[0])
        (p/'joined.cap').write_text(header())
        raw=inputs().splitlines()
        packet='\n'.join(raw[:445]+[(p/'quota.in').read_text()]+raw[445:])
        def compile(code):
            (p/'prog.cpp').write_text(code)
            subprocess.run(['g++','-O3','-std=c++20','-march=native','-I'+str(D),'-I'+t,p/'prog.cpp','-o',p/'exe'],check=True)
        from paint import make
        (p/'correlatelast.hpp').write_text((D/'correlate.hpp').read_text().replace('p(b,k,40','p(b,k,39'))
        compile(make())
        s=subprocess.run([p/'exe',p/'40.keep'],input=packet,text=True,capture_output=True,check=True)
    rows=[list(map(int,r.split()))for r in s.stdout.splitlines()]
    tallies=[list(map(int,r.split()))for r in s.stderr.splitlines()]
    assert len(rows)==tallies[1][5]
    result=dict(checked=dict(rows=rows,tallies=tallies),cpu_s=cpu()-start)
    out=D/'last.json.gz'
    if '--record'in sys.argv:out.write_bytes(gzip.compress(json.dumps(result,separators=(',',':')).encode(),mtime=0))
    else:assert result['checked']==json.loads(gzip.decompress(out.read_bytes()))['checked']
    print(tallies,cpu()-start)
if __name__=='__main__':main()
